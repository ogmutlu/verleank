"""Static analyzers for Python (`spec/spec.py`) and Lean (`lean/Spec.lean`) user specs.

Classifies every `@target` deterministically along orthogonal axes:
- `body`: `"executable"` (concrete body & transitively calls zero `...` stubs) vs. `"stub"`
- `contract`: `"bool"` (fully executable) vs. `"prop"` (contains `forall`/`exists`/`@inductive`/
  `PropLike`, with exact source line & optional hint) vs. `"none"`
- `oracle`: explicit `@oracle(for_=...)` link (or `verleank.toml` override)
"""

from __future__ import annotations

import ast
import json
import re
import shutil
import subprocess
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

from pyspec.checker import FunctionEffects, _decorator_name, _is_ellipsis_body, check_file
from verleank.manifest import (
    BodyKind,
    ContractKind,
    ImplSource,
    PBTRelationKind,
    ProjectManifest,
    TargetSpec,
)
from verleank.scanner import strip_lean_comments_and_strings

_PROP_CALLS: frozenset[str] = frozenset({"forall", "exists"})

_LEAN_DEF_RE = re.compile(
    r"(?ms)^[ \t]*(?:(private)\s+|protected\s+)?(?:def|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\s*(.*?)\s*:\s*([^:=]+?)\s*:="
)
_LEAN_PARAM_RE = re.compile(
    r"\(((?:[A-Za-z_][A-Za-z0-9_']*\s+)*[A-Za-z_][A-Za-z0-9_']*)\s*:\s*([^)]+)\)"
)
_LEAN_PROP_SYNTAX_RE = re.compile(r"(∀|∃|\bforall\b|\bExists\b)")
_LEAN_IND_PROP_RE = re.compile(
    r"(?ms)^[ \t]*(?:private\s+|protected\s+)?inductive\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\b[^:=\n]*(?:\n[ \t]+[^:=\n]*)*:\s*[^\n]*\bProp\b"
)
_LEAN_DECL_START_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:def|abbrev|theorem|lemma|inductive|structure|class|instance|axiom|end\s+Spec)\b"
)

_LEAN_INSPECTOR_PREFIX = "VERLEANK_SPEC_JSON:"
_LEAN_INSPECTOR_SOURCE = """import Spec
import Lean

open Lean Meta in
private def cleanTypeStr (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.set `pp.unicode.fun true |>.set `pp.mvars false) do
    ppExpr e
  let parts := (fmt.pretty.splitOn "\\n").map (fun s => s.trimAscii.toString)
  pure (" ".intercalate (parts.filter (fun s => !s.isEmpty)))

open Lean Meta in
private def isPostDecidable (declName : Name) (cinfo : ConstantInfo) : MetaM Bool := do
  forallTelescope cinfo.type fun fvars retTy => do
    if !retTy.isProp then
      return false
    let app := mkAppN (mkConst declName (cinfo.levelParams.map Level.param)) fvars
    if (← trySynthInstance (mkApp (mkConst ``Decidable) app)) matches .some _ then
      return true
    let cur := (← unfold app declName).expr
    return (← trySynthInstance (mkApp (mkConst ``Decidable) cur)) matches .some _

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Spec | throwError "Spec module not found"
  let constNames := env.header.moduleData[modIdx.toNat]!.constNames
  let mut items : Array Json := #[]
  for n in constNames do
    if n.isInternal || n.isInternalDetail || isPrivateName n then
      continue
    let shortName? : Option String :=
      match n with
      | .str (.str .anonymous "Spec") s => some s
      | .str .anonymous s => some s
      | _ => none
    let some shortName := shortName? | continue
    if shortName.startsWith "_" then
      continue
    let some cinfo := env.find? n | continue
    match cinfo with
    | .defnInfo _ =>
      let (paramsJson, retStr, isProp) ← forallTelescope cinfo.type fun fvars retTy => do
        let mut ps : Array Json := #[]
        for fv in fvars do
          let ldecl ← fv.fvarId!.getDecl
          if ldecl.binderInfo.isExplicit then
            let tyStr ← cleanTypeStr ldecl.type
            ps := ps.push (Json.arr #[Json.str ldecl.userName.toString, Json.str tyStr])
        let rt ← cleanTypeStr retTy
        pure (Json.arr ps, rt, retTy.isProp)
      let isDec ← if isProp then isPostDecidable n cinfo else pure (retStr == "Bool")
      items := items.push (Json.mkObj [
        ("name", Json.str shortName),
        ("kind", Json.str "def"),
        ("params", paramsJson),
        ("ret", Json.str retStr),
        ("is_prop", Json.bool isProp),
        ("is_decidable", Json.bool isDec)
      ])
    | .inductInfo _ =>
      let isProp ← forallTelescope cinfo.type fun _ retTy => pure retTy.isProp
      if isProp then
        items := items.push (Json.mkObj [
          ("name", Json.str shortName),
          ("kind", Json.str "inductive_prop"),
          ("params", Json.arr #[]),
          ("ret", Json.str "Prop"),
          ("is_prop", Json.bool true),
          ("is_decidable", Json.bool false)
        ])
    | _ => pure ()
  IO.println ("VERLEANK_SPEC_JSON:" ++ (Json.arr items).compress)
"""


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


def _py_type_to_lean(py_type: str) -> str:
    return _py_base_type_to_lean(py_type.strip())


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


def _extract_target_options(
    fn: ast.FunctionDef,
) -> tuple[bool, ImplSource, bool, PBTRelationKind | None]:
    """Return `(is_target, impl_source, ffi_enabled, explicit_pbt_relation)` from `@target`."""
    for dec in fn.decorator_list:
        if _decorator_name(dec) != "target":
            continue
        impl_src: ImplSource = "lean"
        ffi_enabled = True
        pbt_rel: PBTRelationKind | None = None
        if isinstance(dec, ast.Call):
            if dec.args:
                raise AnalysisError(
                    f"@target on '{fn.name}' does not accept positional arguments; "
                    "use keyword arguments (`impl=...`, `ffi=...`, `pbt_relation=...`)."
                )
            for kw in dec.keywords:
                if kw.arg == "impl":
                    if (
                        isinstance(kw.value, ast.Constant)
                        and isinstance(kw.value.value, str)
                        and kw.value.value in ("lean", "python")
                    ):
                        impl_src = "python" if kw.value.value == "python" else "lean"
                    else:
                        raise AnalysisError(
                            f"@target(impl=...) on '{fn.name}' must be literal 'lean' or 'python'."
                        )
                elif kw.arg == "ffi":
                    if isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, bool):
                        ffi_enabled = kw.value.value
                    else:
                        raise AnalysisError(
                            f"@target(ffi=...) on '{fn.name}' must be a boolean literal."
                        )
                elif kw.arg == "pbt_relation":
                    if (
                        isinstance(kw.value, ast.Constant)
                        and isinstance(kw.value.value, str)
                        and kw.value.value in ("exact", "contract_and_status")
                    ):
                        pbt_rel = (
                            "contract_and_status"
                            if kw.value.value == "contract_and_status"
                            else "exact"
                        )
                    else:
                        raise AnalysisError(
                            f"@target(pbt_relation=...) on '{fn.name}' must be "
                            "'exact' or 'contract_and_status'."
                        )
                else:
                    raise AnalysisError(
                        f"Unknown @target option '{kw.arg}' on '{fn.name}'. "
                        "Supported options: impl, ffi, pbt_relation."
                    )
        return True, impl_src, ffi_enabled, pbt_rel
    return False, "lean", True, None


def _extract_oracle_target(fn: ast.FunctionDef) -> str | None:
    """Return `target_name` if `fn` has `@oracle(for_=...)`."""
    for dec in fn.decorator_list:
        if _decorator_name(dec) != "oracle":
            continue
        if not isinstance(dec, ast.Call):
            raise AnalysisError(
                f"@oracle on '{fn.name}' requires a target: use `@oracle(for_=\"<target>\")`."
            )
        arg: ast.expr | None = None
        if len(dec.args) > 1:
            raise AnalysisError(
                f"@oracle on '{fn.name}' takes at most one positional argument (`for_`)."
            )
        if dec.args:
            arg = dec.args[0]
        for kw in dec.keywords:
            if kw.arg == "for_":
                if arg is not None:
                    raise AnalysisError(
                        f"@oracle on '{fn.name}' received duplicate `for_` argument."
                    )
                arg = kw.value
            else:
                raise AnalysisError(
                    f"Unknown @oracle option '{kw.arg}' on '{fn.name}'. "
                    "Supported option: for_ (oracles are strictly Python-only)."
                )
        target_name: str | None = None
        if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
            target_name = arg.value
        elif isinstance(arg, ast.Name):
            target_name = arg.id
        if target_name is None or target_name == "":
            raise AnalysisError(
                f"@oracle on '{fn.name}' requires `for_=\"<target>\"` (string or target name)."
            )
        return target_name
    return None


def _has_lean_spec_decorator(fn: ast.FunctionDef) -> bool:
    """Return True if `fn` carries bare `@lean_spec`; reject arguments."""
    for dec in fn.decorator_list:
        if _decorator_name(dec) != "lean_spec":
            continue
        if isinstance(dec, ast.Call):
            raise AnalysisError(
                f"`@lean_spec` on '{fn.name}' takes no arguments; use bare `@lean_spec` on a `@target`."
            )
        return True
    return False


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
    """Transitively find all `@spec` / `@inductive` functions returning `Prop`."""
    prop_helpers: dict[str, tuple[str, str]] = {}

    for name, fn in funcs.items():
        eff = effects.get(name)
        if eff is not None and eff.is_inductive:
            prop_helpers[name] = (f"`@inductive {name}` at {spec_path_rel}:{fn.lineno}", "")
            continue

    # Direct scan of `@spec` bodies for `forall` / `exists` (skip Python-only `@oracle` helpers)
    changed = True
    while changed:
        changed = False
        for name, fn in funcs.items():
            eff = effects.get(name)
            if name in prop_helpers or (eff is not None and eff.is_oracle):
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
    target_opts: dict[str, tuple[ImplSource, bool, PBTRelationKind | None]] = {}
    lean_spec_targets: dict[str, bool] = {}
    oracles: dict[str, str] = {}  # oracle_fn -> target_name
    specs: list[str] = []

    for name in func_order:
        fn = funcs[name]
        eff = effects.get(name)
        is_tgt, impl_src, ffi_ok, pbt_rel = _extract_target_options(fn)
        has_ls = _has_lean_spec_decorator(fn)
        ora_for = _extract_oracle_target(fn)
        if is_tgt and ora_for is not None:
            raise AnalysisError(
                f"Function '{name}' cannot be decorated with both @target and @oracle."
            )
        if has_ls and not is_tgt:
            raise AnalysisError(
                f"`@lean_spec` on '{name}' can only be used on a `@target` function."
            )
        if is_tgt:
            if has_ls and not idiomatic_spec:
                raise AnalysisError(
                    f"`@lean_spec` on '{name}' requires `idiomatic_spec = true` "
                    "(cannot be used with `--direct`)."
                )
            explicit_targets.append(name)
            target_opts[name] = (impl_src, ffi_ok, pbt_rel)
            lean_spec_targets[name] = has_ls
        elif ora_for is not None:
            if _is_ellipsis_body(fn.body):
                raise AnalysisError(
                    f"@oracle function '{name}' must have a fully executable body (no `...` stubs)."
                )
            oracles[name] = ora_for
        elif eff is not None and (eff.is_ghost or eff.is_inductive):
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
            and not (effects.get(name) is not None and effects[name].is_oracle)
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

    # Ensure non-oracle spec/target definitions never call a Python-only `@oracle` function directly.
    if oracles:
        oracle_names = set(oracles.keys())
        for name in [*target_names, *specs]:
            fn = funcs[name]
            for node in ast.walk(fn):
                if isinstance(node, ast.Name) and node.id in oracle_names:
                    raise AnalysisError(
                        f"Spec/target function '{name}' cannot reference @oracle function '{node.id}'. "
                        "Shared helpers must be decorated with `@spec`."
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
        pre_decidable = True
        if requires_decs:
            for dec in requires_decs:
                if dec.args and _find_prop_cause_in_expr(
                    dec.args[0], spec_path_rel=spec_rel, prop_helpers=prop_helpers
                ) is not None:
                    pre_decidable = False
                    break

        is_lean_spec = lean_spec_targets.get(name, False)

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
                if is_lean_spec:
                    contract_reason = f"{contract_reason} + @lean_spec (extended in lean/Spec.lean)"
            else:
                contract = "bool"
                contract_reason = (
                    "executable bool @ensures + @lean_spec (extended in lean/Spec.lean)"
                    if is_lean_spec
                    else "fully executable bool @ensures"
                )
        elif is_lean_spec:
            contract = "prop"
            contract_reason = "@lean_spec (contract defined in lean/Spec.lean)"

        params = [(a.arg, _ann_to_str(a.annotation)) for a in fn.args.args]
        ret_type = _ann_to_str(fn.returns)
        lean_params = [(p_name, _py_base_type_to_lean(p_ty)) for p_name, p_ty in params]
        lean_ret = _py_type_to_lean(ret_type)

        impl_src, ffi_ok, dec_pbt_rel = target_opts.get(name, ("lean", True, None))
        prev = existing_by_name.get(name)
        oracle_name = target_to_oracle.get(name)

        if impl_src == "python":
            if body != "executable":
                raise AnalysisError(
                    f"@target(impl='python') on '{name}' requires a fully executable Python body "
                    "(no `...` stubs or calls to `...` stubs)."
                )
            if not has_post and not is_lean_spec:
                raise AnalysisError(
                    f"@target(impl='python') on '{name}' requires at least one `@ensures` contract "
                    "or `@lean_spec` to verify the Python implementation against."
                )

        if dec_pbt_rel is not None:
            pbt_rel: PBTRelationKind = dec_pbt_rel
        elif prev is not None:
            pbt_rel = prev.pbt_relation
        elif (contract == "prop" or is_lean_spec) and oracle_name is not None:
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
                impl=impl_src,
                lean_spec=is_lean_spec,
                oracle=oracle_name,
                pbt_relation=pbt_rel,
                ffi=ffi_ok,
                has_pre=has_pre,
                pre_decidable=pre_decidable,
                has_post=has_post,
                prop_tip=prop_tip,
            )
        )

    manifest = ProjectManifest(
        name=project_name,
        origin="python",
        idiomatic_spec=idiomatic_spec,
        targets=targets,
        specs=specs,
        oracles=oracles,
        lean_pkg_name=existing_manifest.lean_pkg_name if existing_manifest else "",
    )
    return AnalysisResult(manifest=manifest, notes=notes, used_fallback_targets=used_fallback)


@dataclass(frozen=True)
class _LeanSpecDecl:
    """Extracted top-level declaration metadata from `lean/Spec.lean`."""

    name: str
    kind: str  # "def" | "inductive_prop"
    params: list[tuple[str, str]]
    ret: str
    is_prop: bool
    is_decidable: bool


def _sanitize_lean_param_name(raw_name: str, idx: int) -> str:
    cleaned = raw_name.strip()
    if (
        not cleaned
        or cleaned == "_"
        or "✝" in cleaned
        or not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", cleaned)
    ):
        return f"arg{idx}"
    return cleaned


def _inspect_lean_spec_via_lake(spec_path: Path, *, timeout_s: float = 180.0) -> list[_LeanSpecDecl] | None:
    """Compile `Spec` and inspect Lean's elaborated `Environment` for exact signatures & decidability."""
    lean_dir = spec_path.parent
    lake_bin = shutil.which("lake")
    if lake_bin is None or not (lean_dir / "lakefile.toml").exists():
        return None

    build_proc = subprocess.run(
        [lake_bin, "build", "Spec"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if build_proc.returncode != 0:
        details = (build_proc.stdout + "\n" + build_proc.stderr).strip()
        raise AnalysisError(f"`lake build Spec` failed while analyzing {spec_path}:\n{details}")

    inspector_path = lean_dir / "_verleankInspectSpec.lean"
    inspector_path.write_text(_LEAN_INSPECTOR_SOURCE, encoding="utf-8")
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", str(inspector_path)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    finally:
        inspector_path.unlink(missing_ok=True)

    if proc.returncode != 0:
        details = (proc.stdout + "\n" + proc.stderr).strip()
        raise AnalysisError(f"Lean environment inspection failed on {spec_path}:\n{details}")

    payload_line = next(
        (
            ln[len(_LEAN_INSPECTOR_PREFIX) :].strip()
            for ln in proc.stdout.splitlines()
            if ln.startswith(_LEAN_INSPECTOR_PREFIX)
        ),
        None,
    )
    if payload_line is None:
        return None

    raw_items = json.loads(payload_line)
    decls: list[_LeanSpecDecl] = []
    for item in raw_items:
        params: list[tuple[str, str]] = []
        for idx, pair in enumerate(item.get("params", [])):
            pname = _sanitize_lean_param_name(str(pair[0]), idx)
            pty = " ".join(str(pair[1]).split())
            params.append((pname, pty))
        decls.append(
            _LeanSpecDecl(
                name=str(item["name"]),
                kind=str(item["kind"]),
                params=params,
                ret=" ".join(str(item["ret"]).split()),
                is_prop=bool(item["is_prop"]),
                is_decidable=bool(item["is_decidable"]),
            )
        )
    return decls


def _inspect_lean_spec_fallback(source: str) -> list[_LeanSpecDecl]:
    """Comment-stripped, multiline-aware static fallback when `lake` is unavailable or `--no-compile`."""
    cleaned = strip_lean_comments_and_strings(source)
    ind_props = set(_LEAN_IND_PROP_RE.findall(cleaned))
    decls: list[_LeanSpecDecl] = []

    for ip in sorted(ind_props):
        decls.append(
            _LeanSpecDecl(
                name=ip,
                kind="inductive_prop",
                params=[],
                ret="Prop",
                is_prop=True,
                is_decidable=False,
            )
        )

    matches = list(_LEAN_DEF_RE.finditer(cleaned))
    decl_starts = [m.start() for m in _LEAN_DECL_START_RE.finditer(cleaned)]

    for m in matches:
        is_private = m.group(1) is not None
        if is_private:
            continue
        dname = m.group(2)
        if dname.startswith("_"):
            continue
        params_raw = m.group(3)
        ret_raw = " ".join(m.group(4).split())
        params: list[tuple[str, str]] = []
        idx = 0
        for pm in _LEAN_PARAM_RE.finditer(params_raw):
            pty = " ".join(pm.group(2).split())
            for pname in pm.group(1).split():
                params.append((_sanitize_lean_param_name(pname, idx), pty))
                idx += 1
        # Slice body up to the next top-level Lean declaration (no hardcoded 400-char cutoff)
        next_start = next((pos for pos in decl_starts if pos > m.end()), len(cleaned))
        body_slice = cleaned[m.end() : next_start]
        is_prop = ret_raw == "Prop"
        uses_prop_quant = bool(_LEAN_PROP_SYNTAX_RE.search(body_slice)) or any(
            re.search(rf"\b{re.escape(ip)}\b", body_slice) for ip in ind_props
        )
        is_decidable = (ret_raw == "Bool") or (is_prop and not uses_prop_quant)
        decls.append(
            _LeanSpecDecl(
                name=dname,
                kind="def",
                params=params,
                ret=ret_raw,
                is_prop=is_prop,
                is_decidable=is_decidable,
            )
        )
    return decls


def analyze_lean_spec(
    spec_path: Path,
    *,
    project_name: str,
    existing_manifest: ProjectManifest | None = None,
    use_lean: bool = True,
) -> AnalysisResult:
    """Analyze a Lean-origin `lean/Spec.lean` via Lean's `Environment` (with static fallback)."""
    if not spec_path.exists():
        raise AnalysisError(f"Lean spec file not found: {spec_path}")
    source = spec_path.read_text(encoding="utf-8")

    inspected = _inspect_lean_spec_via_lake(spec_path) if use_lean else None
    decls = inspected if inspected is not None else _inspect_lean_spec_fallback(source)

    defs: dict[str, _LeanSpecDecl] = {}
    def_order: list[str] = []
    ind_props: set[str] = set()
    for d in decls:
        if d.kind == "inductive_prop":
            ind_props.add(d.name)
        else:
            defs[d.name] = d
            def_order.append(d.name)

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
        for d_name in def_order:
            if d_name.endswith("_post"):
                base = d_name[:-5]
                if base not in inferred:
                    inferred.append(base)
            elif d_name.endswith("_spec"):
                base = d_name[:-5]
                if base not in inferred:
                    inferred.append(base)
        if not inferred:
            inferred = [
                d_name
                for d_name in def_order
                if not d_name.endswith("_pre") and d_name not in oracle_to_target and d_name not in ind_props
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
            lean_params = list(defs[spec_def_key].params)
            lean_ret = defs[spec_def_key].ret
        elif post_key is not None:
            post_params = defs[post_key].params
            if len(post_params) >= 1:
                lean_params = list(post_params[:-1])
                lean_ret = post_params[-1][1]
        elif pre_key is not None:
            lean_params = list(defs[pre_key].params)

        contract: ContractKind = "none"
        contract_reason = ""
        if post_key is not None:
            post_decl = defs[post_key]
            if post_decl.ret == "Bool":
                contract = "bool"
                contract_reason = f"`{post_key}` returns `Bool`"
            elif post_decl.is_decidable:
                contract = "bool"
                contract_reason = f"`{post_key}` is a decidable `Prop`"
            else:
                contract = "prop"
                contract_reason = f"`{post_key}` is a non-decidable `Prop` (unbounded quantifier / inductive)"

        if prev is not None and prev.impl == "python":
            raise AnalysisError(
                f"Target '{name}' sets `impl = \"python\"`, which is only supported in Python-origin projects."
            )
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
        pre_decidable = defs[pre_key].is_decidable if pre_key is not None else True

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
                impl="lean",
                oracle=oracle_name,
                pbt_relation=pbt_rel,
                ffi=ffi_ok,
                has_pre=pre_key is not None,
                pre_decidable=pre_decidable,
                has_post=post_key is not None,
            )
        )

    specs = [
        d_name
        for d_name in def_order
        if d_name not in target_names
        and not any(d_name in {f"{t}_pre", f"{t}_post", f"{t}_spec"} for t in target_names)
        and d_name not in oracle_to_target
    ]

    manifest = ProjectManifest(
        name=project_name,
        origin="lean",
        idiomatic_spec=False,
        targets=targets,
        specs=specs,
        oracles=oracles,
        lean_pkg_name=existing_manifest.lean_pkg_name if existing_manifest else "",
    )
    return AnalysisResult(manifest=manifest)


# ---------------------------------------------------------------------------
# Rust + Aeneas projects: exact signatures and dependency closures from Lean's `Environment`
# ---------------------------------------------------------------------------

_RUST_ENV_INSPECTOR_PREFIX = "VERLEANK_RUST_ENV_JSON:"
_RUST_ENV_INSPECTOR_FILE = "_verleankInspectRust.lean"
_RUST_ENV_INSPECTOR_TEMPLATE = """import Lean
{imports}

open Aeneas Aeneas.Std Result

open Lean Meta in
private def verleankPP (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.set `pp.unicode.fun true |>.set `pp.mvars false) do
    ppExpr e
  let parts := (fmt.pretty 100000).splitOn "\\n" |>.map (fun s => s.trimAscii.toString)
  pure (" ".intercalate (parts.filter (fun s => !s.isEmpty)))

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let nsMods : Array Name := #[{ns_modules}]
  let scanMods : Array Name := nsMods ++ #[{extra_modules}]
  let nsIdxs := nsMods.filterMap fun m => env.getModuleIdx? m
  let inNs (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx => nsIdxs.contains idx
    | none => false
  let mut items : Array Json := #[]
  for modName in scanMods do
    let some modIdx := env.getModuleIdx? modName | continue
    for n in env.header.moduleData[modIdx.toNat]!.constNames do
      let some cinfo := env.find? n | continue
      let isThm := cinfo matches .thmInfo _
      let mut used := cinfo.type.getUsedConstants
      if !isThm then
        if let some v := cinfo.value? (allowOpaque := true) then
          used := used ++ v.getUsedConstants
      -- Dependencies on translated constants. Auxiliary proofs (`_proof_n`, irrelevant by proof
      -- irrelevance) are dropped and match compilers (canonical for their signature, shared between
      -- definitions by Lean's matcher cache) are looked through, so only semantic content remains.
      let mut deps : Array String := #[]
      let mut work : Array Name := used
      let mut seen : NameSet := {}
      let mut fuel : Nat := 200000
      while fuel > 0 && !work.isEmpty do
        fuel := fuel - 1
        let c := work.back!
        work := work.pop
        if c == n || seen.contains c then continue
        seen := seen.insert c
        if !inNs c then continue
        match env.find? c with
        | none => continue
        | some (.thmInfo _) => continue
        | some ci =>
          if isMatcherCore env c then
            work := work ++ ci.type.getUsedConstants
            if let some v := ci.value? (allowOpaque := true) then
              work := work ++ v.getUsedConstants
          else
            deps := deps.push (privateToUserName c).toString
      if fuel == 0 then
        throwError "verleank: dependency traversal of {n} did not terminate"
      let kind :=
        match cinfo with
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | _ => "other"
      let mut fields : List (String × Json) := [
        ("name", Json.str (privateToUserName n).toString),
        ("module", Json.str modName.toString),
        ("kind", Json.str kind),
        ("deps", Json.arr (deps.map Json.str))]
      if kind == "def" && !n.isInternalDetail then
        let sig ← forallTelescope cinfo.type fun fvars retTy => do
          let mut ps : Array Json := #[]
          for fv in fvars do
            let ldecl ← fv.fvarId!.getDecl
            let tyStr ← verleankPP ldecl.type
            ps := ps.push (Json.arr #[
              Json.str ldecl.userName.toString,
              Json.str tyStr,
              Json.bool ldecl.binderInfo.isExplicit])
          let retStr ← verleankPP retTy
          let inner ←
            if retTy.isAppOfArity ``Aeneas.Std.Result 1 then
              pure (Json.str (← verleankPP retTy.appArg!))
            else
              pure Json.null
          pure [("params", Json.arr ps), ("ret", Json.str retStr), ("result_inner", inner),
                ("is_prop", Json.bool retTy.isProp)]
        fields := fields ++ sig
      items := items.push (Json.mkObj fields)
  IO.println ("VERLEANK_RUST_ENV_JSON:" ++ (Json.arr items).compress)
"""


@dataclass(frozen=True)
class RustEnvDecl:
    """One constant of the translated crate / locked spec, as elaborated by Lean."""

    name: str
    module: str
    kind: str
    deps: tuple[str, ...] = ()
    params: tuple[tuple[str, str, bool], ...] = ()  # (binder name, pretty type, is explicit)
    ret: str = ""
    result_inner: str | None = None  # `T` when the declaration returns `Result T`
    is_prop: bool = False
    has_signature: bool = False

    @property
    def explicit_param_types(self) -> list[str]:
        return [ty for _, ty, explicit in self.params if explicit]

    @property
    def is_generic(self) -> bool:
        return any(not explicit for _, _, explicit in self.params)


def render_rust_env_inspector(namespace: str, *, with_spec: bool, with_challenge: bool) -> str:
    """Render the Lean script that dumps signatures + dependency edges as one JSON line."""
    imports = [f"import {namespace}.Types", f"import {namespace}.Funs"]
    extra: list[str] = []
    if with_spec:
        imports.append("import Spec")
        extra.append("`Spec")
    if with_challenge:
        imports.append("import Challenge")
        extra.append("`Challenge")
    return (
        _RUST_ENV_INSPECTOR_TEMPLATE.replace("{imports}", "\n".join(imports))
        .replace("{ns_modules}", f"`{namespace}.Types, `{namespace}.Funs")
        .replace("{extra_modules}", ", ".join(extra))
    )


def parse_rust_env_payload(stdout: str) -> list[RustEnvDecl] | None:
    """Parse the inspector's `VERLEANK_RUST_ENV_JSON:` line (None if absent)."""
    payload = next(
        (
            ln[len(_RUST_ENV_INSPECTOR_PREFIX) :].strip()
            for ln in stdout.splitlines()
            if ln.startswith(_RUST_ENV_INSPECTOR_PREFIX)
        ),
        None,
    )
    if payload is None:
        return None
    decls: list[RustEnvDecl] = []
    for item in json.loads(payload):
        has_sig = "params" in item
        inner = item.get("result_inner")
        decls.append(
            RustEnvDecl(
                name=str(item["name"]),
                module=str(item["module"]),
                kind=str(item["kind"]),
                deps=tuple(str(d) for d in item.get("deps", [])),
                params=tuple(
                    (str(p[0]), " ".join(str(p[1]).split()), bool(p[2])) for p in item.get("params", [])
                ),
                ret=" ".join(str(item.get("ret", "")).split()),
                result_inner=" ".join(str(inner).split()) if isinstance(inner, str) else None,
                is_prop=bool(item.get("is_prop", False)),
                has_signature=has_sig,
            )
        )
    return decls


def inspect_rust_lean_env(
    lean_dir: Path,
    namespace: str,
    *,
    with_spec: bool,
    with_challenge: bool = False,
    timeout_s: float = 300.0,
) -> list[RustEnvDecl]:
    """Build the translated crate (+ `Spec` / `Challenge`) and dump its elaborated environment."""
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        raise AnalysisError("`lake` executable not found on PATH (required for Rust + Aeneas projects).")
    build_targets = [namespace, *(["Spec"] if with_spec else []), *(["Challenge"] if with_challenge else [])]
    build_proc = subprocess.run(
        [lake_bin, "build", *build_targets],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if build_proc.returncode != 0:
        details = (build_proc.stdout + "\n" + build_proc.stderr).strip()
        raise AnalysisError(f"`lake build {' '.join(build_targets)}` failed in {lean_dir}:\n{details}")

    inspector_path = lean_dir / _RUST_ENV_INSPECTOR_FILE
    inspector_path.write_text(
        render_rust_env_inspector(namespace, with_spec=with_spec, with_challenge=with_challenge),
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", str(inspector_path)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    finally:
        inspector_path.unlink(missing_ok=True)
    decls = parse_rust_env_payload(proc.stdout) if proc.returncode == 0 else None
    if decls is None:
        details = (proc.stdout + "\n" + proc.stderr).strip()
        raise AnalysisError(f"Lean environment inspection failed in {lean_dir}:\n{details}")
    return decls


_RUST_BINDER_RESERVED: frozenset[str] = frozenset({"res", "expected", "holds", "h_pre"})


def _rust_binder_names(params: tuple[tuple[str, str, bool], ...]) -> list[tuple[str, str]]:
    """Sanitized, pairwise-distinct `(binder, type)` pairs for the Challenge theorem."""
    out: list[tuple[str, str]] = []
    used: set[str] = set(_RUST_BINDER_RESERVED)
    for idx, (raw, ty, _explicit) in enumerate(params):
        name = _sanitize_lean_param_name(raw, idx)
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) or name == "_":
            name = f"arg{idx}"
        base = name
        suffix = 1
        while name in used:
            name = f"{base}_{suffix}"
            suffix += 1
        used.add(name)
        out.append((name, ty))
    return out


def _sig_text(decl: RustEnvDecl) -> str:
    binders = " ".join(f"({n} : {t})" for n, t, explicit in decl.params if explicit)
    return f"{decl.name} {binders} : {decl.ret}".replace("  ", " ")


def analyze_rust_project(
    env_decls: list[RustEnvDecl],
    existing_manifest: ProjectManifest,
    *,
    namespace: str,
    crate_name: str,
    root_functions: list[str],
    rust_type_of: Callable[[str], str | None],
) -> AnalysisResult:
    """Match locked contracts with translated Rust functions and classify every target.

    `--spec lean` : `Spec.<t>_post` (+ optional `Spec.<t>_pre`) in `lean/Spec.lean`.
    `--spec rust` : `spec::<t>_post` / `spec::<t>_spec` (+ optional `spec::<t>_pre`) in
                    `rust/src/spec.rs`, translated to `<Namespace>.spec.<t>_*`.
    The verified implementation is always the crate-root function `<Namespace>.<t>`.
    """
    spec_source = existing_manifest.effective_spec_source
    by_name = {d.name: d for d in env_decls if d.has_signature}
    spec_prefix = f"{namespace}.spec." if spec_source == "rust" else "Spec."
    spec_file = "rust/src/spec.rs" if spec_source == "rust" else "lean/Spec.lean"
    contract_names = [d.name[len(spec_prefix) :] for d in env_decls if d.has_signature and d.name.startswith(spec_prefix)]
    contract_set = set(contract_names)

    target_names: list[str] = []
    for short in contract_names:
        for suffix in ("_post", "_spec") if spec_source == "rust" else ("_post",):
            if short.endswith(suffix) and "." not in short:
                tname = short[: -len(suffix)]
                if tname and tname not in target_names:
                    target_names.append(tname)
    for short in contract_names:
        if short.endswith("_pre") and "." not in short and short[: -len("_pre")] not in target_names:
            expected = "`_post`" if spec_source == "lean" else "`_post` or `_spec`"
            raise AnalysisError(
                f"`{spec_prefix}{short}` in `{spec_file}` has no matching {expected} contract "
                f"for target `{short[: -len('_pre')]}`."
            )
    if not target_names:
        hint = (
            "`def <target>_post (args...) (res : T) : Prop` inside `namespace Spec`"
            if spec_source == "lean"
            else "`pub fn <target>_post(args..., res: &T) -> bool` or `pub fn <target>_spec(args...) -> T`"
        )
        raise AnalysisError(f"No verification targets found in `{spec_file}`: declare {hint}.")

    target_names.sort()  # stable, toolchain-independent order for `Challenge.lean`
    root_set = set(root_functions)
    targets: list[TargetSpec] = []
    for tname in target_names:
        fn = by_name.get(f"{namespace}.{tname}")
        if fn is None or tname not in root_set:
            raise AnalysisError(
                f"Contract for `{tname}` in `{spec_file}` has no matching crate-root function "
                f"`pub fn {tname}(...)` in `rust/src/lib.rs` (translated name `{namespace}.{tname}`)."
            )
        if fn.is_generic:
            raise AnalysisError(
                f"Target `{tname}` is generic; verification targets must be monomorphic "
                "(wrap the generic function in a concrete entry point)."
            )
        if fn.result_inner is None:
            raise AnalysisError(
                f"`{namespace}.{tname}` does not return `Result _` (unexpected Aeneas translation: `{_sig_text(fn)}`)."
            )
        fn_types = fn.explicit_param_types
        ret_inner = fn.result_inner

        pre = by_name.get(f"{spec_prefix}{tname}_pre") if f"{tname}_pre" in contract_set else None
        post = by_name.get(f"{spec_prefix}{tname}_post") if f"{tname}_post" in contract_set else None
        ref = (
            by_name.get(f"{spec_prefix}{tname}_spec")
            if spec_source == "rust" and f"{tname}_spec" in contract_set
            else None
        )

        def _mismatch(decl: RustEnvDecl, expected: str) -> AnalysisError:
            return AnalysisError(
                f"Signature mismatch for target `{tname}`:\n"
                f"  implementation: {_sig_text(fn)}\n"
                f"  contract:       {_sig_text(decl)}\n"
                f"  expected `{decl.name}` to have shape {expected}."
            )

        fn_shape = " ".join(f"({t})" for t in fn_types)
        if spec_source == "lean":
            if pre is not None and (pre.is_generic or pre.explicit_param_types != fn_types or not pre.is_prop):
                raise _mismatch(pre, f"`{fn_shape} : Prop`")
            if post is not None and (
                post.is_generic or post.explicit_param_types != [*fn_types, ret_inner] or not post.is_prop
            ):
                raise _mismatch(post, f"`{fn_shape} (res : {ret_inner}) : Prop`")
        else:
            if pre is not None and (
                pre.is_generic or pre.explicit_param_types != fn_types or pre.result_inner != "Bool"
            ):
                raise _mismatch(pre, f"`{fn_shape} : Result Bool`")
            if post is not None and (
                post.is_generic
                or post.explicit_param_types != [*fn_types, ret_inner]
                or post.result_inner != "Bool"
            ):
                raise _mismatch(post, f"`{fn_shape} (res : {ret_inner}) : Result Bool`")
            if ref is not None and (
                ref.is_generic or ref.explicit_param_types != fn_types or ref.result_inner != ret_inner
            ):
                raise _mismatch(ref, f"`{fn_shape} : Result ({ret_inner})`")

        lean_params = _rust_binder_names(tuple(p for p in fn.params if p[2]))
        contract: ContractKind = (
            "prop" if spec_source == "lean" else ("bool" if post is not None else "none")
        )
        targets.append(
            TargetSpec(
                name=tname,
                body="executable" if ref is not None else "stub",
                contract=contract,
                params=[(n, rust_type_of(ty) or ty) for n, ty in lean_params],
                ret_type=rust_type_of(ret_inner) or ret_inner,
                lean_params=lean_params,
                lean_ret_type=ret_inner,
                impl="rust",
                ffi=False,
                has_pre=pre is not None,
                pre_decidable=spec_source == "rust",
                has_post=post is not None,
            )
        )

    reserved = {f"{t}{s}" for t in target_names for s in ("_pre", "_post", "_spec")}
    specs = [short for short in contract_names if short not in reserved and "." not in short]
    manifest = ProjectManifest(
        name=existing_manifest.name,
        origin="rust",
        idiomatic_spec=False,
        targets=targets,
        specs=specs,
        lean_pkg_name=existing_manifest.lean_pkg_name,
        spec_source=spec_source,
        rust_crate_name=crate_name,
        rust_namespace=namespace,
        lock_impl=existing_manifest.lock_impl,
        aeneas_dir=existing_manifest.aeneas_dir,
    )
    return AnalysisResult(manifest=manifest)


def check_locked_spec_closure(
    env_decls: list[RustEnvDecl],
    *,
    namespace: str,
    decl_sources: dict[str, tuple[str, str]],
    locked_sources: tuple[str, ...],
    target_names: list[str],
    with_challenge: bool,
) -> list[str]:
    """Ensure nothing the locked spec means depends on agent-editable Rust code.

    Every constant that belongs to the locked spec — declarations translated from locked Rust
    sources, everything in `lean/Spec.lean`, and (when requested) the statement of each locked
    `Challenge` theorem — may reference translated constants only if they are themselves owned by
    a locked Rust source. The sole exception is a Challenge theorem naming its target function.
    Ownership is decided on Lean's elaborated `Environment`, so name shadowing cannot fool it.
    """
    # Local import: `verleank.aeneas` is only needed for Rust projects.
    from verleank.aeneas import owning_declaration

    ns_modules = {f"{namespace}.Types", f"{namespace}.Funs"}

    def owner_source(const: str) -> str | None:
        owner = owning_declaration(const, decl_sources)
        return decl_sources[owner][0] if owner is not None else None

    target_consts = {f"{namespace}.{t}" for t in target_names}
    errors: list[str] = []
    seen: set[tuple[str, str]] = set()
    for decl in env_decls:
        allowed_extra: set[str] = set()
        if decl.module in ns_modules:
            if owner_source(decl.name) not in locked_sources:
                continue
            origin = f"locked `rust/{owner_source(decl.name)}`"
        elif decl.module == "Spec":
            origin = "locked `lean/Spec.lean`"
        elif decl.module == "Challenge" and with_challenge:
            if decl.kind != "theorem":
                continue
            origin = "locked `lean/Challenge.lean`"
            allowed_extra = target_consts
        else:
            continue
        for dep in decl.deps:
            if dep in allowed_extra:
                continue
            src = owner_source(dep)
            if src in locked_sources:
                continue
            key = (decl.name, dep)
            if key in seen:
                continue
            seen.add(key)
            where = f"`rust/{src}`" if src is not None and src != "" else "an unlocked translated declaration"
            errors.append(
                f"`{decl.name}` ({origin}) depends on `{dep}` from {where}, which is not locked. "
                "Move everything a specification relies on into `rust/src/types.rs` / `rust/src/spec.rs`."
            )
    return errors
