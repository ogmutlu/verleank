"""Static analyzers for Python (`spec/spec.py`) and Lean (`lean/Spec.lean`) user specs.

Classifies every `@target` deterministically along orthogonal axes:
- `body`: `"executable"` (concrete body & transitively calls zero `...` stubs) vs. `"stub"`
- `contract`: `"bool"` (fully executable) vs. `"prop"` (contains `forall`/`exists`/`@inductive`/
  `PropLike`, with exact source line & optional hint) vs. `"none"`
- `oracle`: explicit `@oracle(for_=...)` link (or `verleank.toml` override)
"""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass, field
from pathlib import Path

from pyspec.checker import FunctionEffects, _decorator_name, check_file
from verleank.manifest import (
    BodyKind,
    ContractKind,
    PBTRelationKind,
    ProjectManifest,
    TargetSpec,
)

_PROP_CALLS: frozenset[str] = frozenset({"forall", "exists"})

_LEAN_DEF_RE = re.compile(
    r"(?m)^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(.*?)\s*:\s*([^\n:=]+?)\s*:="
)
_LEAN_PARAM_RE = re.compile(
    r"\(((?:[A-Za-z_][A-Za-z0-9_']*\s+)*[A-Za-z_][A-Za-z0-9_']*)\s*:\s*([^)]+)\)"
)
_LEAN_PROP_SYNTAX_RE = re.compile(r"(∀|∃|\bforall\b|\bExists\b)")
_LEAN_IND_PROP_RE = re.compile(r"(?m)^\s*inductive\s+([A-Za-z_][A-Za-z0-9_']*)\b[^\n]*:\s*[^\n]*\bProp\b")


class AnalysisError(Exception):
    """Raised when a user spec cannot be analyzed or fails checker validation."""


@dataclass
class AnalysisResult:
    """Output of statically analyzing a Python or Lean user spec."""

    manifest: ProjectManifest
    notes: list[str] = field(default_factory=list)
    used_fallback_targets: bool = False


def _ann_to_str(ann: ast.expr | None) -> str:
    if ann is None:
        return "None"
    return ast.unparse(ann)


def _py_type_to_lean(py_type: str, *, fallible: bool = False) -> str:
    t = py_type.strip()
    base = _py_base_type_to_lean(t)
    if fallible:
        return f"Except PyCompat.PyError ({base})"
    return base


def _py_base_type_to_lean(t: str) -> str:
    if t == "int":
        return "Int"
    if t == "bool":
        return "Bool"
    if t == "str":
        return "String"
    if t == "None":
        return "Unit"
    if t.startswith("list[") and t.endswith("]"):
        inner = _py_base_type_to_lean(t[5:-1].strip())
        return f"Array ({inner})"
    if t.startswith("Optional[") and t.endswith("]"):
        inner = _py_base_type_to_lean(t[9:-1].strip())
        return f"Option ({inner})"
    if "|" in t:
        parts = [p.strip() for p in t.split("|")]
        if len(parts) == 2 and "None" in parts:
            other = parts[0] if parts[1] == "None" else parts[1]
            return f"Option ({_py_base_type_to_lean(other)})"
    return t


def _extract_target_options(fn: ast.FunctionDef) -> tuple[bool, bool, PBTRelationKind | None]:
    """Return `(is_target, ffi_enabled, explicit_pbt_relation)` from `@target` decorator."""
    for dec in fn.decorator_list:
        if _decorator_name(dec) != "target":
            continue
        ffi_enabled = True
        pbt_rel: PBTRelationKind | None = None
        if isinstance(dec, ast.Call):
            for kw in dec.keywords:
                if kw.arg == "ffi" and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, bool):
                    ffi_enabled = kw.value.value
                elif (
                    kw.arg == "pbt_relation"
                    and isinstance(kw.value, ast.Constant)
                    and isinstance(kw.value.value, str)
                    and kw.value.value in ("exact", "contract_and_status")
                ):
                    pbt_rel = (
                        "contract_and_status"
                        if kw.value.value == "contract_and_status"
                        else "exact"
                    )
        return True, ffi_enabled, pbt_rel
    return False, True, None


def _extract_oracle_target(fn: ast.FunctionDef) -> str | None:
    """Return target name if `fn` has `@oracle(for_=...)` or `@oracle(...)`."""
    for dec in fn.decorator_list:
        if _decorator_name(dec) != "oracle":
            continue
        if isinstance(dec, ast.Call):
            arg: ast.expr | None = None
            if dec.args:
                arg = dec.args[0]
            else:
                for kw in dec.keywords:
                    if kw.arg == "for_":
                        arg = kw.value
                        break
            if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                return arg.value
            if isinstance(arg, ast.Name):
                return arg.id
    return None


def _has_decorator(fn: ast.FunctionDef, name: str) -> bool:
    return any(_decorator_name(d) == name for d in fn.decorator_list)


def _find_prop_cause_in_expr(
    node: ast.AST,
    *,
    spec_path_rel: str,
    prop_helpers: dict[str, tuple[str, str]],
) -> tuple[str, str] | None:
    """Return `(reason, optional_tip)` if `node` uses any non-executable `Prop` construct."""
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
            cname = sub.func.id
            line = getattr(sub, "lineno", 0)
            if cname in _PROP_CALLS:
                tip = ""
                if (
                    cname == "forall"
                    and sub.args
                    and isinstance(sub.args[0], ast.Name)
                    and sub.args[0].id == "int"
                ):
                    tip = (
                        "Tip: for bounded integer ranges [lo, hi), use "
                        "`forall_in_range(lo, hi, ...)` to keep the contract executable (`bool`)."
                    )
                return f"`{cname}` at {spec_path_rel}:{line}", tip
            if cname in prop_helpers:
                helper_reason, helper_tip = prop_helpers[cname]
                return f"`{cname}` (which uses {helper_reason})", helper_tip
    return None


def _compute_prop_helpers(
    funcs: dict[str, ast.FunctionDef],
    effects: dict[str, FunctionEffects],
    spec_path_rel: str,
) -> dict[str, tuple[str, str]]:
    """Transitively find all `@spec` / `@inductive` / `@lean_spec` functions returning `Prop`."""
    prop_helpers: dict[str, tuple[str, str]] = {}

    for name, fn in funcs.items():
        eff = effects.get(name)
        if eff is not None and eff.is_inductive:
            prop_helpers[name] = (f"`@inductive {name}` at {spec_path_rel}:{fn.lineno}", "")
            continue
        if eff is not None and eff.lean_target is not None:
            ret_str = _ann_to_str(fn.returns)
            if ret_str in {"Prop", "PropLike"}:
                prop_helpers[name] = (
                    f"`@lean_spec({eff.lean_target!r}) -> {ret_str}` at {spec_path_rel}:{fn.lineno}",
                    "",
                )
            continue

    # Direct scan of `@spec` bodies for `forall` / `exists`
    changed = True
    while changed:
        changed = False
        for name, fn in funcs.items():
            if name in prop_helpers:
                continue
            cause = _find_prop_cause_in_expr(
                fn, spec_path_rel=spec_path_rel, prop_helpers=prop_helpers
            )
            if cause is not None:
                prop_helpers[name] = cause
                changed = True
                continue
            ret_str = _ann_to_str(fn.returns)
            if ret_str == "Prop":
                prop_helpers[name] = (f"`-> Prop` annotation at {spec_path_rel}:{fn.lineno}", "")
                changed = True

    return prop_helpers


def analyze_python_spec(
    spec_path: Path,
    *,
    project_name: str,
    idiomatic_spec: bool = True,
    existing_manifest: ProjectManifest | None = None,
    run_stage1: bool = True,
) -> AnalysisResult:
    """Run Stage 1+2 checker on `spec/spec.py` and classify all targets, specs, and oracles."""
    checked = check_file(spec_path, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(err) for err in checked.all_errors)
        raise AnalysisError(f"Checker rejected {spec_path}:\n{formatted}")

    source = spec_path.read_text(encoding="utf-8")
    tree = ast.parse(source)
    spec_rel = "spec/spec.py"

    funcs: dict[str, ast.FunctionDef] = {}
    func_order: list[str] = []
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            funcs[stmt.name] = stmt
            func_order.append(stmt.name)

    effects = checked.effects
    prop_helpers = _compute_prop_helpers(funcs, effects, spec_rel)

    explicit_targets: list[str] = []
    target_opts: dict[str, tuple[bool, PBTRelationKind | None]] = {}
    oracles: dict[str, str] = {}  # oracle_fn -> target_name
    specs: list[str] = []

    for name in func_order:
        fn = funcs[name]
        eff = effects.get(name)
        is_tgt, ffi_ok, pbt_rel = _extract_target_options(fn)
        ora_for = _extract_oracle_target(fn)
        if is_tgt and ora_for is not None:
            raise AnalysisError(
                f"Function '{name}' cannot be decorated with both @target and @oracle."
            )
        if is_tgt:
            explicit_targets.append(name)
            target_opts[name] = (ffi_ok, pbt_rel)
        elif ora_for is not None:
            if eff is not None and (eff.is_contract_only or eff.calls_contract_only):
                raise AnalysisError(
                    f"@oracle function '{name}' must have a fully executable body (no `...` stubs)."
                )
            oracles[name] = ora_for
        elif eff is not None and (eff.is_ghost or eff.is_inductive or eff.lean_target is not None):
            specs.append(name)

    notes: list[str] = []
    used_fallback = False
    if explicit_targets:
        target_names = explicit_targets
    else:
        used_fallback = True
        # Fallback for specs without explicit `@target`: public non-spec, non-oracle functions
        target_names = [
            name
            for name in func_order
            if not name.startswith("_")
            and name not in specs
            and name not in oracles
        ]
        if target_names:
            notes.append(
                "No explicit `@target` decorator found; inferred targets: "
                + ", ".join(target_names)
                + ". Add `@target` to make entrypoints explicit."
            )

    if not target_names:
        raise AnalysisError(
            f"No @target functions found in {spec_path}. Decorate at least one function with `@target`."
        )

    # Validate `@oracle(for_=...)` links
    target_to_oracle: dict[str, str] = {}
    for ora_name, tgt_name in oracles.items():
        if tgt_name not in target_names:
            raise AnalysisError(
                f"@oracle(for_={tgt_name!r}) on '{ora_name}' references unknown target '{tgt_name}'. "
                f"Available targets: {target_names}."
            )
        if tgt_name in target_to_oracle:
            raise AnalysisError(
                f"Target '{tgt_name}' has multiple @oracle functions: "
                f"'{target_to_oracle[tgt_name]}' and '{ora_name}'."
            )
        target_to_oracle[tgt_name] = ora_name

    # Preserve user overrides from existing verleank.toml when present
    existing_by_name = (
        {t.name: t for t in existing_manifest.targets} if existing_manifest is not None else {}
    )

    targets: list[TargetSpec] = []
    for name in target_names:
        fn = funcs[name]
        eff = effects[name]
        body: BodyKind = (
            "stub" if (eff.is_contract_only or eff.calls_contract_only) else "executable"
        )

        requires_decs = [
            d for d in fn.decorator_list if isinstance(d, ast.Call) and _decorator_name(d) == "requires"
        ]
        ensures_decs = [
            d for d in fn.decorator_list if isinstance(d, ast.Call) and _decorator_name(d) == "ensures"
        ]
        has_pre = bool(requires_decs) or body == "stub"
        has_post = bool(ensures_decs)

        contract: ContractKind = "none"
        contract_reason = ""
        prop_tip = ""
        if ensures_decs:
            prop_cause: tuple[str, str] | None = None
            for dec in ensures_decs:
                if dec.args:
                    prop_cause = _find_prop_cause_in_expr(
                        dec.args[0], spec_path_rel=spec_rel, prop_helpers=prop_helpers
                    )
                    if prop_cause is not None:
                        break
            if prop_cause is not None:
                contract = "prop"
                contract_reason, prop_tip = prop_cause
            else:
                contract = "bool"
                contract_reason = "fully executable bool @ensures"

        params = [(a.arg, _ann_to_str(a.annotation)) for a in fn.args.args]
        ret_type = _ann_to_str(fn.returns)
        lean_params = [(p_name, _py_base_type_to_lean(p_ty)) for p_name, p_ty in params]
        lean_ret = _py_type_to_lean(ret_type, fallible=eff.is_fallible)

        ffi_ok, dec_pbt_rel = target_opts.get(name, (True, None))
        prev = existing_by_name.get(name)
        oracle_name = target_to_oracle.get(name)

        if dec_pbt_rel is not None:
            pbt_rel: PBTRelationKind = dec_pbt_rel
        elif prev is not None:
            pbt_rel = prev.pbt_relation
        elif contract == "prop" and oracle_name is not None:
            pbt_rel = "contract_and_status"
        else:
            pbt_rel = "exact"

        if prev is not None and name not in target_opts:
            ffi_ok = prev.ffi

        targets.append(
            TargetSpec(
                name=name,
                body=body,
                contract=contract,
                contract_reason=contract_reason,
                params=params,
                ret_type=ret_type,
                lean_params=lean_params,
                lean_ret_type=lean_ret,
                fallible=eff.is_fallible,
                oracle=oracle_name,
                pbt_relation=pbt_rel,
                ffi=ffi_ok,
                has_pre=has_pre,
                has_post=has_post,
                prop_tip=prop_tip,
            )
        )

    uses_pycompat = any(
        e.uses_pycompat
        for e in effects.values()
        if not e.is_contract_only and not e.calls_contract_only
    )

    manifest = ProjectManifest(
        name=project_name,
        origin="python",
        idiomatic_spec=idiomatic_spec,
        uses_pycompat=uses_pycompat,
        targets=targets,
        specs=specs,
        oracles=oracles,
        lean_pkg_name=existing_manifest.lean_pkg_name if existing_manifest else "",
    )
    return AnalysisResult(manifest=manifest, notes=notes, used_fallback_targets=used_fallback)


def analyze_lean_spec(
    spec_path: Path,
    *,
    project_name: str,
    existing_manifest: ProjectManifest | None = None,
) -> AnalysisResult:
    """Statically analyze a Lean-origin `lean/Spec.lean` and merge with `verleank.toml` roles."""
    if not spec_path.exists():
        raise AnalysisError(f"Lean spec file not found: {spec_path}")
    source = spec_path.read_text(encoding="utf-8")

    defs: dict[str, tuple[list[tuple[str, str]], str, str]] = {}
    def_order: list[str] = []
    for m in _LEAN_DEF_RE.finditer(source):
        dname = m.group(1)
        params_raw = m.group(2)
        ret_raw = m.group(3).strip()
        params: list[tuple[str, str]] = []
        for pm in _LEAN_PARAM_RE.finditer(params_raw):
            pty = pm.group(2).strip()
            for pname in pm.group(1).split():
                params.append((pname, pty))
        # Grab slice of body up to next blank-separated decl for simple Prop syntax inspection
        body_snippet = source[m.end() : m.end() + 400]
        defs[dname] = (params, ret_raw, body_snippet)
        def_order.append(dname)

    ind_props = set(_LEAN_IND_PROP_RE.findall(source))
    oracles = dict(existing_manifest.oracles) if existing_manifest else {}
    oracle_to_target = dict(oracles)
    target_to_oracle = {v: k for k, v in oracles.items()}

    existing_targets = existing_manifest.targets if existing_manifest else []
    existing_by_name = {t.name: t for t in existing_targets}

    if existing_targets:
        target_names = [t.name for t in existing_targets]
    else:
        # Infer from `<name>_post` or `<name>_spec` or public non-helper defs
        inferred: list[str] = []
        for d in def_order:
            if d.endswith("_post"):
                base = d[:-5]
                if base not in inferred:
                    inferred.append(base)
            elif d.endswith("_spec"):
                base = d[:-5]
                if base not in inferred:
                    inferred.append(base)
        if not inferred:
            inferred = [
                d
                for d in def_order
                if not d.endswith("_pre") and d not in oracle_to_target and d not in ind_props
            ]
        target_names = inferred

    if not target_names:
        raise AnalysisError(
            f"No targets found in {spec_path}. Define `<name>_post` / `<name>_spec` or list "
            "`[[targets]]` in `verleank.toml`."
        )

    targets: list[TargetSpec] = []
    for name in target_names:
        prev = existing_by_name.get(name)
        spec_def_key = f"{name}_spec" if f"{name}_spec" in defs else (name if name in defs else None)
        pre_key = f"{name}_pre" if f"{name}_pre" in defs else None
        post_key = f"{name}_post" if f"{name}_post" in defs else None

        body: BodyKind = "executable" if spec_def_key is not None else "stub"
        lean_params: list[tuple[str, str]] = []
        lean_ret = prev.lean_ret_type if prev else "Int"

        if spec_def_key is not None:
            lean_params, lean_ret, _ = defs[spec_def_key]
        elif post_key is not None:
            post_params, _, _ = defs[post_key]
            if len(post_params) >= 1:
                lean_params = post_params[:-1]
                lean_ret = post_params[-1][1]
        elif pre_key is not None:
            lean_params, _, _ = defs[pre_key]

        contract: ContractKind = "none"
        contract_reason = ""
        if post_key is not None:
            _, post_ret, post_body = defs[post_key]
            uses_prop_quant = bool(_LEAN_PROP_SYNTAX_RE.search(post_body)) or any(
                re.search(rf"\b{re.escape(ip)}\b", post_body) for ip in ind_props
            )
            if post_ret == "Bool":
                contract = "bool"
                contract_reason = f"`{post_key}` returns `Bool`"
            elif uses_prop_quant:
                contract = "prop"
                contract_reason = f"`{post_key}` uses unbounded quantifier / inductive `Prop`"
            else:
                contract = "bool"
                contract_reason = f"`{post_key}` is a decidable `Prop`"

        oracle_name = (
            prev.oracle
            if (prev is not None and prev.oracle is not None)
            else target_to_oracle.get(name)
        )
        pbt_rel: PBTRelationKind = (
            prev.pbt_relation
            if prev is not None
            else (
                "contract_and_status"
                if (contract == "prop" and oracle_name is not None)
                else "exact"
            )
        )
        ffi_ok = prev.ffi if prev else True
        fallible = "Except" in lean_ret

        targets.append(
            TargetSpec(
                name=name,
                body=body,
                contract=contract,
                contract_reason=contract_reason,
                params=prev.params if prev and prev.params else [(p, t) for p, t in lean_params],
                ret_type=prev.ret_type if prev and prev.ret_type else lean_ret,
                lean_params=lean_params,
                lean_ret_type=lean_ret,
                fallible=fallible,
                oracle=oracle_name,
                pbt_relation=pbt_rel,
                ffi=ffi_ok,
                has_pre=pre_key is not None,
                has_post=post_key is not None,
            )
        )

    uses_pycompat = bool(re.search(r"(?m)^\s*import\s+PyCompat\b", source))
    specs = [
        d
        for d in def_order
        if d not in target_names
        and not any(d in {f"{t}_pre", f"{t}_post", f"{t}_spec"} for t in target_names)
        and d not in oracle_to_target
    ]

    manifest = ProjectManifest(
        name=project_name,
        origin="lean",
        idiomatic_spec=False,
        uses_pycompat=uses_pycompat,
        targets=targets,
        specs=specs,
        oracles=oracles,
        lean_pkg_name=existing_manifest.lean_pkg_name if existing_manifest else "",
    )
    return AnalysisResult(manifest=manifest)
