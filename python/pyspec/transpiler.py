"""Deterministic Python-to-Lean 4 transpiler (`py2lean`) targeting `SpecCore` + `PyCompat`.

Translates strictly checked `pyspec` Python modules into read-only Lean 4.36.0
specification files:
- Pure non-failing functions emit plain Lean `A → B` (and NEVER import `PyCompat`).
- Fallible functions (`//`, `%`, checked indexing, `raise`) emit `Except PyError α`
  using `PyCompat.pyDiv`, `PyCompat.pyMod`, `PyCompat.pyGet`, `PyCompat.pySet`.
- Slicing emits `PyCompat.pySlice`.
- `@requires` / `@ensures` emit `<fn>_pre` and `<fn>_post` (preserving docstrings).
- `@spec` ghost functions emit pure Lean `def`s.
- `@inductive` / `@rule` emit Lean `inductive ... : ... → Prop`.
- `@lean_spec("Lean.Decl")` emits a typed Lean `abbrev` wrapper.
- `@dataclass(frozen=True)` emits a Lean `structure ... deriving Repr, DecidableEq`.
"""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pyspec.ast_lower import LowerError, lower_module_strict
from pyspec.checker import (
    CheckError,
    FunctionEffects,
    _extract_union_variants,
    _is_type_alias_ann,
    _tuple_return_heads,
    _type_head,
    check_ast,
    check_file,
    check_source,
)
from pyspec.lean_printer import print_module
from pyspec.transpiler_core import transpile_module as _transpile_pyir_module

TranspileBackend = Literal["legacy", "verified", "auto"]


class TranspileError(Exception):
    """Raised when `py2lean` encounters an unchecked or unsupported construct."""


OPTION_RETURNING_BUILTINS: frozenset[str] = frozenset(
    {"max_range", "min_range", "first_index_of"}
)

PY_ERROR_MAP: dict[str, str] = {
    "IndexError": "PyError.indexError",
    "ZeroDivisionError": "PyError.zeroDivisionError",
    "ValueError": "PyError.valueError",
    "KeyError": "PyError.keyError",
}

LEAN_RESERVED_KEYWORDS: frozenset[str] = frozenset(
    {
        "abbrev",
        "axiom",
        "break",
        "by",
        "class",
        "coinductive",
        "continue",
        "decreasing_by",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "exists",
        "export",
        "extends",
        "for",
        "forall",
        "from",
        "fun",
        "have",
        "if",
        "import",
        "in",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "instance",
        "lemma",
        "let",
        "macro",
        "match",
        "mut",
        "mutual",
        "namespace",
        "noncomputable",
        "notation",
        "opaque",
        "open",
        "partial",
        "postfix",
        "prefix",
        "private",
        "protected",
        "rec",
        "return",
        "section",
        "set_option",
        "show",
        "structure",
        "syntax",
        "termination_by",
        "then",
        "theorem",
        "universe",
        "unsafe",
        "variable",
        "where",
        "while",
        "with",
    }
)


def _lean_ident(name: str) -> str:
    """Escape Python identifiers that collide with Lean 4 reserved keywords."""
    return f"{name}_" if name in LEAN_RESERVED_KEYWORDS else name


def _decorator_name(dec: ast.expr) -> str | None:
    if isinstance(dec, ast.Name):
        return dec.id
    if isinstance(dec, ast.Attribute):
        return dec.attr
    if isinstance(dec, ast.Call):
        return _decorator_name(dec.func)
    return None


def _is_optional_annotation(ann: ast.expr | None) -> bool:
    if ann is None:
        return False
    if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
        return ann.value.id == "Optional"
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        left_none = isinstance(ann.left, ast.Constant) and ann.left.value is None
        right_none = isinstance(ann.right, ast.Constant) and ann.right.value is None
        return left_none or right_none
    return False


def _is_prop_annotation(ann: ast.expr | None) -> bool:
    return isinstance(ann, ast.Name) and ann.id in {"Prop", "PropLike"}


def _transpile_type(ann: ast.expr | None) -> str:
    if ann is None:
        return "Int"
    if isinstance(ann, ast.Constant) and ann.value is None:
        return "Unit"
    if isinstance(ann, ast.Name):
        mapping = {
            "int": "Int",
            "bool": "Bool",
            "str": "String",
            "None": "Unit",
            "Prop": "Prop",
            "PropLike": "Prop",
        }
        return mapping.get(ann.id, ann.id)
    if isinstance(ann, ast.Subscript):
        base = ann.value.id if isinstance(ann.value, ast.Name) else ""
        if base in {"list", "Sequence", "Seq"}:
            return f"Array ({_transpile_type(ann.slice)})"
        if base == "Optional":
            return f"Option ({_transpile_type(ann.slice)})"
        if base == "dict" and isinstance(ann.slice, ast.Tuple) and len(ann.slice.elts) == 2:
            kt = _transpile_type(ann.slice.elts[0])
            vt = _transpile_type(ann.slice.elts[1])
            return f"List ({kt} × {vt})"
        if base == "tuple":
            if isinstance(ann.slice, ast.Tuple):
                parts = [_transpile_type(e) for e in ann.slice.elts]
                return "(" + " × ".join(parts) + ")"
            return _transpile_type(ann.slice)
        if base in {"Multiset", "MathSet"}:
            return f"Array ({_transpile_type(ann.slice)})"
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        if isinstance(ann.right, ast.Constant) and ann.right.value is None:
            return f"Option ({_transpile_type(ann.left)})"
        if isinstance(ann.left, ast.Constant) and ann.left.value is None:
            return f"Option ({_transpile_type(ann.right)})"
    raise TranspileError(f"Unsupported type annotation: {ast.dump(ann)}")


def _format_doc_comment(doc: str | None) -> list[str]:
    if doc is None or doc == "":
        return []
    cleaned = doc.strip()
    if "\n" not in cleaned:
        return [f"/-- {cleaned} -/"]
    lines = ["/--"]
    lines.extend(cleaned.splitlines())
    lines.append("-/")
    return lines


def _extract_variant_expr(stmts: list[ast.stmt]) -> tuple[ast.expr | None, list[ast.stmt]]:
    """Extract an optional `variant(expr)` call and strip `invariant(...)` hints from a loop body."""
    variant_expr: ast.expr | None = None
    remaining: list[ast.stmt] = []
    for s in stmts:
        if (
            isinstance(s, ast.Expr)
            and isinstance(s.value, ast.Call)
            and isinstance(s.value.func, ast.Name)
        ):
            if s.value.func.id == "variant" and len(s.value.args) == 1:
                variant_expr = s.value.args[0]
                continue
            if s.value.func.id == "invariant":
                continue
        remaining.append(s)
    return variant_expr, remaining


def _is_bool_typed_prop_expr(expr: ast.expr) -> bool:
    """Heuristic for whether a Python expression in a `Prop` position evaluates to a Lean `Bool`."""
    if isinstance(expr, ast.Constant) and isinstance(expr.value, bool):
        return True
    return False


@dataclass
class TranspileOptions:
    """Configuration for Lean 4 emission."""

    namespace: str | None = None
    emit_spec_suffix: bool = True


def _tuple_proj(base: str, idx: int, total: int) -> str:
    """Emit right-nested Lean tuple projection for index `idx` of a `total`-tuple."""
    if idx == total - 1:
        return base + (".2" * idx)
    return base + (".2" * idx) + ".1"


def _annotation_names(ann: ast.expr | None) -> set[str]:
    if ann is None:
        return set()
    return {node.id for node in ast.walk(ann) if isinstance(node, ast.Name)}


class _LeanEmitter:
    """Deterministic AST -> Lean 4.36.0 code generator."""

    def __init__(
        self,
        tree: ast.Module,
        effects: dict[str, FunctionEffects],
        options: TranspileOptions,
    ) -> None:
        self.tree = tree
        self.effects = effects
        self.options = options
        self.uses_pycompat = any(
            e.uses_pycompat
            for e in effects.values()
            if not e.is_contract_only and not e.calls_contract_only
        )
        self.uses_intrinsic = False
        self.option_funcs: set[str] = set(OPTION_RETURNING_BUILTINS)
        self.func_defs: dict[str, ast.FunctionDef] = {}
        self.func_returns: dict[str, str] = {}
        self.func_return_tuples: dict[str, list[str]] = {}
        self.const_names: set[str] = set()
        self.class_defs: dict[str, ast.ClassDef] = {}
        self.dataclass_fields: dict[str, list[tuple[str, str, ast.expr]]] = {}
        self.dataclass_field_heads: dict[str, dict[str, str]] = {}
        self.sum_types: dict[str, list[str]] = {}
        self.variant_to_sum: dict[str, str] = {}
        self.beq_only_types: set[str] = set()
        self.local_types: dict[str, str] = {}
        self.temp_counter = 0

        for stmt in tree.body:
            if isinstance(stmt, ast.ClassDef):
                self.class_defs[stmt.name] = stmt
                fields: list[tuple[str, str, ast.expr]] = []
                heads: dict[str, str] = {}
                for item in stmt.body:
                    if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                        fields.append((item.target.id, _transpile_type(item.annotation), item.annotation))
                        heads[item.target.id] = _type_head(item.annotation) or "unknown"
                self.dataclass_fields[stmt.name] = fields
                self.dataclass_field_heads[stmt.name] = heads
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and _is_type_alias_ann(stmt.annotation)
                and stmt.value is not None
            ):
                variants = _extract_union_variants(stmt.value)
                if variants is not None and len(variants) > 0:
                    self.sum_types[stmt.target.id] = variants
                    for v in variants:
                        self.variant_to_sum[v] = stmt.target.id
            elif isinstance(stmt, ast.FunctionDef):
                self.func_defs[stmt.name] = stmt
                self.func_returns[stmt.name] = _type_head(stmt.returns) or "unknown"
                self.func_return_tuples[stmt.name] = _tuple_return_heads(stmt.returns)
                if _is_optional_annotation(stmt.returns):
                    self.option_funcs.add(stmt.name)
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                self.const_names.add(stmt.target.id)
            elif (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
            ):
                self.const_names.add(stmt.targets[0].id)

        # Any sum type or structure transitively containing a sum type derives `Repr, BEq`
        # (Lean 4's `deriving DecidableEq` does not support nested `Array` inductives).
        self.beq_only_types = set(self.sum_types.keys())
        changed = True
        while changed:
            changed = False
            for cname, fields in self.dataclass_fields.items():
                if cname in self.variant_to_sum or cname in self.beq_only_types:
                    continue
                referenced: set[str] = set()
                for _, _, ann in fields:
                    referenced |= _annotation_names(ann)
                if referenced & self.beq_only_types:
                    self.beq_only_types.add(cname)
                    changed = True

    def _fresh_tmp(self) -> str:
        name = f"_t{self.temp_counter}"
        self.temp_counter += 1
        return name

    def _is_concat_expr(self, expr: ast.expr) -> bool:
        if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
            return True
        if isinstance(expr, ast.List):
            return True
        if isinstance(expr, ast.Name):
            return self.local_types.get(expr.id) in {"str", "list"}
        if isinstance(expr, ast.Attribute):
            base_t = self._expr_head_type(expr.value)
            if base_t in self.dataclass_field_heads:
                return self.dataclass_field_heads[base_t].get(expr.attr) in {"str", "list"}
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            if expr.func.id == "str":
                return True
            if self.func_returns.get(expr.func.id) in {"str", "list"}:
                return True
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            return self._is_concat_expr(expr.left) or self._is_concat_expr(expr.right)
        return False

    def _expr_head_type(self, expr: ast.expr) -> str:
        if isinstance(expr, ast.Constant):
            if isinstance(expr.value, bool):
                return "bool"
            if isinstance(expr.value, int):
                return "int"
            if isinstance(expr.value, str):
                return "str"
            return "unknown"
        if isinstance(expr, ast.Name):
            return self.local_types.get(expr.id, "unknown")
        if isinstance(expr, ast.List):
            return "list"
        if isinstance(expr, ast.Attribute):
            base_t = self._expr_head_type(expr.value)
            if base_t in self.dataclass_field_heads:
                return self.dataclass_field_heads[base_t].get(expr.attr, "unknown")
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            fname = expr.func.id
            if fname == "str":
                return "str"
            if fname in self.func_returns:
                return self.func_returns[fname]
            if fname in self.class_defs:
                return fname
        return "unknown"

    def _resolve_ctor_args(
        self, cls_name: str, pos_args: list[str], kw_args: dict[str, str]
    ) -> list[str]:
        fields = self.dataclass_fields[cls_name]
        ordered: list[str] = []
        for idx, (fname, _, _) in enumerate(fields):
            if idx < len(pos_args):
                ordered.append(pos_args[idx])
            elif fname in kw_args:
                ordered.append(kw_args[fname])
            else:
                raise TranspileError(f"Missing field '{fname}' in constructor '{cls_name}(...)'.")
        return ordered

    def _emit_ctor_call(
        self, cls_name: str, pos_args: list[str], kw_args: dict[str, str]
    ) -> str:
        ordered = self._resolve_ctor_args(cls_name, pos_args, kw_args)
        if cls_name in self.variant_to_sum:
            ctor = f"{self.variant_to_sum[cls_name]}.{cls_name}"
        else:
            ctor = f"{cls_name}.mk"
        if not ordered:
            return ctor
        return f"({ctor} " + " ".join(f"({a})" for a in ordered) + ")"

    def emit(self) -> str:
        body_blocks: list[str] = []

        for stmt in self.tree.body:
            if isinstance(stmt, (ast.Import, ast.ImportFrom)):
                continue
            if (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                continue
            if isinstance(stmt, ast.ClassDef):
                if stmt.name in self.variant_to_sum:
                    continue
                body_blocks.append(self._emit_dataclass(stmt))
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and _is_type_alias_ann(stmt.annotation)
            ):
                body_blocks.append(self._emit_sum_type(stmt.target.id))
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                body_blocks.append(self._emit_const_ann(stmt))
            elif (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
            ):
                body_blocks.append(self._emit_const_assign(stmt))
            elif isinstance(stmt, ast.FunctionDef):
                body_blocks.append(self._emit_function(stmt))

        header: list[str] = []
        if self.uses_intrinsic:
            header.append("import Std.WP")
        header.append("import SpecCore")
        if self.uses_pycompat:
            header.append("import PyCompat")

        mod_doc = ast.get_docstring(self.tree)
        if mod_doc is not None and mod_doc != "":
            header.append("")
            header.append("/-!")
            header.append(mod_doc.strip())
            header.append("-/")

        if self.uses_intrinsic:
            header.append("")
            header.append("set_option experimental.intrinsic true")

        if self.options.namespace is not None and self.options.namespace != "":
            header.append("")
            header.append(f"namespace {self.options.namespace}")

        opens = ["SpecCore"]
        if self.uses_pycompat:
            opens.append("PyCompat")
        header.append("")
        header.append("open " + " ".join(opens))

        out_parts = ["\n".join(header)] + [b for b in body_blocks if b.strip()]
        if self.options.namespace is not None and self.options.namespace != "":
            out_parts.append(f"end {self.options.namespace}")
        return "\n\n".join(out_parts) + "\n"

    def _emit_sum_type(self, sum_name: str) -> str:
        variants = self.sum_types[sum_name]
        lines = [f"inductive {sum_name} where"]
        for vname in variants:
            fields = self.dataclass_fields.get(vname, [])
            if not fields:
                lines.append(f"  | {vname}")
            else:
                f_sig = " ".join(f"({_lean_ident(fname)} : {ft})" for fname, ft, _ in fields)
                lines.append(f"  | {vname} {f_sig}")
        lines.append("  deriving Repr, BEq")
        return "\n".join(lines)

    def _emit_dataclass(self, cls: ast.ClassDef) -> str:
        lines = _format_doc_comment(ast.get_docstring(cls))
        lines.append(f"structure {cls.name} where")
        for item in cls.body:
            if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                lean_t = _transpile_type(item.annotation)
                lines.append(f"  {_lean_ident(item.target.id)} : {lean_t}")
        deriving = "Repr, BEq" if cls.name in self.beq_only_types else "Repr, DecidableEq"
        lines.append(f"  deriving {deriving}")
        return "\n".join(lines)

    def _emit_const_ann(self, stmt: ast.AnnAssign) -> str:
        assert isinstance(stmt.target, ast.Name)
        lean_t = _transpile_type(stmt.annotation)
        assert stmt.value is not None
        val = self._emit_pure_expr(stmt.value)
        return f"def {stmt.target.id} : {lean_t} :=\n  {val}"

    def _emit_const_assign(self, stmt: ast.Assign) -> str:
        assert isinstance(stmt.targets[0], ast.Name)
        val = self._emit_pure_expr(stmt.value)
        return f"def {stmt.targets[0].id} : Int :=\n  {val}"

    def _emit_function(self, fn: ast.FunctionDef) -> str:
        eff = self.effects[fn.name]
        if eff.is_inductive:
            return self._emit_inductive(fn)
        if eff.lean_target is not None:
            return self._emit_lean_spec(fn, eff.lean_target)

        sections: list[str] = []
        req_lambdas, ens_lambdas = self._extract_contracts(fn)
        param_names = [a.arg for a in fn.args.args]
        ret_lean = _transpile_type(fn.returns)

        is_abstract = eff.is_contract_only or eff.calls_contract_only

        # Emit `@requires` as `<name>_pre` when present or contract-only
        if req_lambdas or is_abstract:
            pre_clauses = [self._emit_contract_body(lam, param_names, None) for lam in req_lambdas]
            pre_body = " ∧ ".join(pre_clauses) if pre_clauses else "True"
            pre_params = self._params_sig(fn, used_text=pre_body)
            sections.append(f"def {fn.name}_pre {pre_params} : Prop :=\n  {pre_body}")

        # Emit `@ensures` as `<name>_post` when present
        if ens_lambdas:
            ens_clauses = [
                self._emit_contract_body(lam, param_names, "res") for lam in ens_lambdas
            ]
            post_body = " ∧ ".join(ens_clauses)
            post_params = self._params_sig(fn, used_text=post_body)
            res_binder = "res" if re.search(r"\bres\b", post_body) else "_res"
            post_lines = _format_doc_comment(ast.get_docstring(fn)) if is_abstract else []
            post_lines.append(
                f"def {fn.name}_post {post_params} ({res_binder} : {ret_lean}) : Prop :=\n  {post_body}"
            )
            sections.append("\n".join(post_lines))

        # Emit executable definition for concrete (non-contract-only) functions
        if not is_abstract:
            if eff.is_ghost:
                sections.append(self._emit_ghost_def(fn))
            else:
                sections.append(self._emit_exec_def(fn, eff))

        return "\n\n".join(sections)

    def _params_sig(self, fn: ast.FunctionDef, *, used_text: str | None = None) -> str:
        parts: list[str] = []
        for a in fn.args.args:
            pname = _lean_ident(a.arg)
            if used_text is not None and not re.search(rf"\b{re.escape(pname)}\b", used_text):
                pname = f"_{a.arg}"
            parts.append(f"({pname} : {_transpile_type(a.annotation)})")
        return " ".join(parts)

    def _extract_contracts(self, fn: ast.FunctionDef) -> tuple[list[ast.expr], list[ast.expr]]:
        reqs: list[ast.expr] = []
        enss: list[ast.expr] = []
        for dec in fn.decorator_list:
            if isinstance(dec, ast.Call):
                dname = _decorator_name(dec.func)
                if dname == "requires" and dec.args:
                    reqs.append(dec.args[0])
                elif dname == "ensures" and dec.args:
                    enss.append(dec.args[0])
        return reqs, enss

    def _emit_contract_body(
        self, expr: ast.expr, param_names: list[str], res_name: str | None
    ) -> str:
        rename: dict[str, str] = {}
        body = expr
        if isinstance(expr, ast.Lambda):
            expected = list(param_names) + ([res_name] if res_name is not None else [])
            for idx, larg in enumerate(expr.args.args):
                if idx < len(expected):
                    rename[larg.arg] = expected[idx]
            body = expr.body
        return self._emit_prop_expr(body, rename)

    def _emit_lean_spec(self, fn: ast.FunctionDef, target: str) -> str:
        lines = _format_doc_comment(ast.get_docstring(fn))
        params = self._params_sig(fn)
        arg_names = " ".join(a.arg for a in fn.args.args)
        ret_lean = _transpile_type(fn.returns)
        call = f"{target} {arg_names}".strip()
        lines.append(f"abbrev {fn.name} {params} : {ret_lean} :=\n  {call}")
        return "\n".join(lines)

    def _emit_inductive(self, fn: ast.FunctionDef) -> str:
        lines = _format_doc_comment(ast.get_docstring(fn))
        param_types = [_transpile_type(a.annotation) for a in fn.args.args]
        sig = " → ".join(param_types + ["Prop"])
        lines.append(f"inductive {fn.name} : {sig} where")
        for stmt in fn.body:
            if isinstance(stmt, ast.FunctionDef) and "rule" in [
                _decorator_name(d) for d in stmt.decorator_list
            ]:
                rparams = self._params_sig(stmt)
                ret_stmts = [s for s in stmt.body if isinstance(s, ast.Return) and s.value is not None]
                assert ret_stmts and ret_stmts[0].value is not None
                clause = self._emit_horn_rule(ret_stmts[0].value)
                lines.append(f"  | {stmt.name} {rparams} : {clause}")
        return "\n".join(lines)

    def _emit_horn_rule(self, expr: ast.expr) -> str:
        if (
            isinstance(expr, ast.Call)
            and isinstance(expr.func, ast.Name)
            and expr.func.id == "implies"
            and len(expr.args) == 2
        ):
            premises = self._flatten_conjunction(expr.args[0])
            prem_strs = [self._emit_prop_expr(p, {}) for p in premises]
            concl = self._emit_horn_rule(expr.args[1])
            return " → ".join(prem_strs + [concl])
        return self._emit_prop_expr(expr, {})

    def _flatten_conjunction(self, expr: ast.expr) -> list[ast.expr]:
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitAnd):
            return self._flatten_conjunction(expr.left) + self._flatten_conjunction(expr.right)
        if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
            out: list[ast.expr] = []
            for v in expr.values:
                out.extend(self._flatten_conjunction(v))
            return out
        return [expr]

    def _emit_ghost_def(self, fn: ast.FunctionDef) -> str:
        lines = _format_doc_comment(ast.get_docstring(fn))
        params = self._params_sig(fn)
        ret_lean = _transpile_type(fn.returns)
        stmts = [
            s
            for s in fn.body
            if not (
                isinstance(s, ast.Expr)
                and isinstance(s.value, ast.Constant)
                and isinstance(s.value.value, str)
            )
        ]
        if _is_prop_annotation(fn.returns):
            body_str = self._emit_prop_body(stmts, indent=2)
            lines.append(f"def {_lean_ident(fn.name)} {params} : {ret_lean} :=\n{body_str}")
            return "\n".join(lines)
        if len(stmts) == 1 and isinstance(stmts[0], ast.Return) and stmts[0].value is not None:
            body_str = self._emit_pure_expr(stmts[0].value)
            lines.append(f"def {_lean_ident(fn.name)} {params} : {ret_lean} :=\n  {body_str}")
            return "\n".join(lines)
        return self._emit_exec_def(fn, self.effects[fn.name], force_name=_lean_ident(fn.name))

    def _emit_prop_body(self, stmts: list[ast.stmt], indent: int) -> str:
        """Emit a structured `Prop`-valued function body (`return`, `match`, `if`)."""
        pad = " " * indent
        clean = [
            s
            for s in stmts
            if not (
                isinstance(s, ast.Expr)
                and isinstance(s.value, ast.Constant)
                and isinstance(s.value.value, str)
            )
        ]
        if len(clean) == 1 and isinstance(clean[0], ast.Return) and clean[0].value is not None:
            return f"{pad}{self._emit_prop_expr(clean[0].value, {})}"
        if len(clean) == 1 and isinstance(clean[0], ast.Match):
            m = clean[0]
            subj = self._emit_prop_term(m.subject, {})
            out = [f"{pad}match {subj} with"]
            for case in m.cases:
                pat_str, _ = self._emit_match_pattern(case.pattern)
                arm_body = self._emit_prop_body(case.body, indent + 2)
                out.append(f"{pad}| {pat_str} =>\n{arm_body}")
            return "\n".join(out)
        if len(clean) == 1 and isinstance(clean[0], ast.If):
            s_if = clean[0]
            cond = self._emit_prop_expr(s_if.test, {})
            t_body = self._emit_prop_body(s_if.body, indent + 2)
            e_body = self._emit_prop_body(s_if.orelse, indent + 2) if s_if.orelse else f"{pad}  True"
            return f"{pad}if {cond} then\n{t_body}\n{pad}else\n{e_body}"
        raise TranspileError(
            "Unsupported statement sequence in `Prop`-returning `@spec` function."
        )

    def _emit_exec_def(
        self, fn: ast.FunctionDef, eff: FunctionEffects, *, force_name: str | None = None
    ) -> str:
        lines = _format_doc_comment(ast.get_docstring(fn))
        lean_name = _lean_ident(
            force_name
            if force_name is not None
            else (f"{fn.name}_spec" if self.options.emit_spec_suffix else fn.name)
        )
        params = self._params_sig(fn)
        ret_base = _transpile_type(fn.returns)
        ret_is_opt = _is_optional_annotation(fn.returns)
        ret_sig = f"Except PyError ({ret_base})" if eff.is_fallible else ret_base

        # Check if function contains any `while` loop without `variant(...)`
        has_unbounded_while = self._has_unbounded_while(fn.body)
        if self._has_bounded_while(fn.body):
            self.uses_intrinsic = True

        stmts = [
            s
            for s in fn.body
            if not (
                isinstance(s, ast.Expr)
                and isinstance(s.value, ast.Constant)
                and isinstance(s.value.value, str)
            )
        ]

        # Optional top-level `variant(expr)` -> `termination_by Int.toNat (expr)`
        fn_variant_expr, stmts = _extract_variant_expr(stmts)

        self.temp_counter = 0
        self.local_types = {a.arg: (_type_head(a.annotation) or "unknown") for a in fn.args.args}
        # Fast path for single-return pure expression
        if (
            not eff.is_fallible
            and fn_variant_expr is None
            and len(stmts) == 1
            and isinstance(stmts[0], ast.Return)
            and stmts[0].value is not None
        ):
            expr_str = self._wrap_return_value(stmts[0].value, ret_is_opt)
            lines.append(f"def {lean_name} {params} : {ret_sig} :=\n  {expr_str}")
            return "\n".join(lines)

        defined_vars: set[str] = {a.arg for a in fn.args.args}
        do_lines = self._emit_do_block(
            stmts,
            indent=2,
            defined_vars=defined_vars,
            fallible=eff.is_fallible,
            ret_is_opt=ret_is_opt,
        )
        prefix = "partial def" if has_unbounded_while else "def"
        do_head = "do" if eff.is_fallible else "Id.run do"
        lines.append(f"{prefix} {lean_name} {params} : {ret_sig} := {do_head}")
        lines.extend(do_lines)
        if fn_variant_expr is not None:
            meas_str = self._emit_pure_expr(fn_variant_expr)
            lines.append(f"termination_by Int.toNat ({meas_str})")
            lines.append(
                "decreasing_by all_goals (try simp only [decide_eq_true_eq, Array.size_push] at *; omega)"
            )
        return "\n".join(lines)

    def _has_bounded_while(self, stmts: list[ast.stmt]) -> bool:
        for s in ast.walk(ast.Module(body=stmts, type_ignores=[])):
            if isinstance(s, ast.While):
                v, _ = _extract_variant_expr(s.body)
                if v is not None:
                    return True
        return False

    def _has_unbounded_while(self, stmts: list[ast.stmt]) -> bool:
        for s in ast.walk(ast.Module(body=stmts, type_ignores=[])):
            if isinstance(s, ast.While):
                v, _ = _extract_variant_expr(s.body)
                if v is None:
                    return True
        return False

    def _wrap_return_value(self, expr: ast.expr, ret_is_opt: bool, *, raw: str | None = None) -> str:
        if isinstance(expr, ast.Constant) and expr.value is None:
            return "none"
        rendered = raw if raw is not None else self._emit_pure_expr(expr)
        if not ret_is_opt:
            return rendered
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            if expr.func.id in self.option_funcs:
                return rendered
        return f"some ({rendered})"

    def _emit_do_block(
        self,
        stmts: list[ast.stmt],
        *,
        indent: int,
        defined_vars: set[str],
        fallible: bool,
        ret_is_opt: bool,
    ) -> list[str]:
        pad = " " * indent
        out: list[str] = []
        for stmt in stmts:
            if isinstance(stmt, ast.Pass):
                continue
            if (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                continue
            if isinstance(stmt, ast.Return):
                if stmt.value is None:
                    out.append(f"{pad}return ()")
                else:
                    lifted, expr_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                    for l in lifted:
                        out.append(f"{pad}{l}")
                    ret_expr = self._wrap_return_value(stmt.value, ret_is_opt, raw=expr_str)
                    out.append(f"{pad}return {ret_expr}")
            elif isinstance(stmt, ast.Raise):
                out.append(f"{pad}throw {self._emit_raise_exc(stmt.exc)}")
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                name = stmt.target.id
                lean_v = _lean_ident(name)
                lean_t = _transpile_type(stmt.annotation)
                assert stmt.value is not None
                lifted, val_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                for l in lifted:
                    out.append(f"{pad}{l}")
                self.local_types[name] = _type_head(stmt.annotation) or "unknown"
                if name in defined_vars:
                    out.append(f"{pad}{lean_v} := {val_str}")
                else:
                    defined_vars.add(name)
                    out.append(f"{pad}let mut {lean_v} : {lean_t} := {val_str}")
            elif isinstance(stmt, ast.Assign):
                target = stmt.targets[0]
                if isinstance(target, ast.Name):
                    name = target.id
                    lean_v = _lean_ident(name)
                    lifted, val_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                    for l in lifted:
                        out.append(f"{pad}{l}")
                    self.local_types[name] = self._expr_head_type(stmt.value)
                    if name in defined_vars:
                        out.append(f"{pad}{lean_v} := {val_str}")
                    else:
                        defined_vars.add(name)
                        out.append(f"{pad}let mut {lean_v} := {val_str}")
                elif isinstance(target, ast.Tuple) and all(
                    isinstance(e, ast.Name) for e in target.elts
                ):
                    lifted, val_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                    for l in lifted:
                        out.append(f"{pad}{l}")
                    tmp = self._fresh_tmp()
                    out.append(f"{pad}let {tmp} := {val_str}")
                    elem_types: list[str] = []
                    if isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name):
                        elem_types = self.func_return_tuples.get(stmt.value.func.id, [])
                    elif isinstance(stmt.value, ast.Tuple):
                        elem_types = [self._expr_head_type(e) for e in stmt.value.elts]
                    total = len(target.elts)
                    for idx, elt in enumerate(target.elts):
                        assert isinstance(elt, ast.Name)
                        ename = elt.id
                        lean_e = _lean_ident(ename)
                        proj = _tuple_proj(tmp, idx, total)
                        if idx < len(elem_types):
                            self.local_types[ename] = elem_types[idx]
                        if ename in defined_vars:
                            out.append(f"{pad}{lean_e} := {proj}")
                        else:
                            defined_vars.add(ename)
                            out.append(f"{pad}let mut {lean_e} := {proj}")
                elif isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name):
                    arr_name = _lean_ident(target.value.id)
                    l1, idx_str = self._emit_exec_expr(target.slice, fallible=fallible)
                    l2, val_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                    for l in l1 + l2:
                        out.append(f"{pad}{l}")
                    self.uses_pycompat = True
                    out.append(f"{pad}{arr_name} ← pySet {arr_name} ({idx_str}) ({val_str})")
                else:
                    raise TranspileError(f"Unsupported assignment target: {ast.dump(target)}")
            elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
                name = _lean_ident(stmt.target.id)
                lifted, rhs_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                for l in lifted:
                    out.append(f"{pad}{l}")
                op_str = self._binop_symbol(stmt.op)
                if op_str in {"//", "%"}:
                    self.uses_pycompat = True
                    fn_op = "pyDiv" if op_str == "//" else "pyMod"
                    out.append(f"{pad}{name} ← {fn_op} ({name}) ({rhs_str})")
                else:
                    out.append(f"{pad}{name} := {name} {op_str} ({rhs_str})")
            elif isinstance(stmt, ast.Expr):
                if (
                    isinstance(stmt.value, ast.Call)
                    and isinstance(stmt.value.func, ast.Attribute)
                    and isinstance(stmt.value.func.value, ast.Name)
                ):
                    recv = _lean_ident(stmt.value.func.value.id)
                    meth = stmt.value.func.attr
                    if meth == "append" and len(stmt.value.args) == 1:
                        lifted, arg_str = self._emit_exec_expr(
                            stmt.value.args[0], fallible=fallible
                        )
                        for l in lifted:
                            out.append(f"{pad}{l}")
                        out.append(f"{pad}{recv} := {recv}.push ({arg_str})")
                        continue
                    if meth == "extend" and len(stmt.value.args) == 1:
                        lifted, arg_str = self._emit_exec_expr(
                            stmt.value.args[0], fallible=fallible
                        )
                        for l in lifted:
                            out.append(f"{pad}{l}")
                        out.append(f"{pad}{recv} := {recv} ++ ({arg_str})")
                        continue
                    if meth == "pop" and not stmt.value.args:
                        out.append(f"{pad}{recv} := {recv}.pop")
                        continue
                if (
                    isinstance(stmt.value, ast.Call)
                    and isinstance(stmt.value.func, ast.Name)
                    and stmt.value.func.id in {"invariant", "variant"}
                ):
                    continue
                lifted, expr_str = self._emit_exec_expr(stmt.value, fallible=fallible)
                for l in lifted:
                    out.append(f"{pad}{l}")
                out.append(f"{pad}let _ := {expr_str}")
            elif isinstance(stmt, ast.If):
                lifted, cond_str = self._emit_exec_expr(stmt.test, fallible=fallible)
                for l in lifted:
                    out.append(f"{pad}{l}")
                out.append(f"{pad}if {cond_str} then")
                then_lines = self._emit_do_block(
                    stmt.body,
                    indent=indent + 2,
                    defined_vars=set(defined_vars),
                    fallible=fallible,
                    ret_is_opt=ret_is_opt,
                )
                out.extend(then_lines or [f"{pad}  pure ()"])
                if stmt.orelse:
                    out.append(f"{pad}else")
                    else_lines = self._emit_do_block(
                        stmt.orelse,
                        indent=indent + 2,
                        defined_vars=set(defined_vars),
                        fallible=fallible,
                        ret_is_opt=ret_is_opt,
                    )
                    out.extend(else_lines or [f"{pad}  pure ()"])
            elif isinstance(stmt, ast.For) and isinstance(stmt.target, ast.Name):
                var = stmt.target.id
                lean_var = _lean_ident(var)
                loop_vars = set(defined_vars) | {var}
                if (
                    isinstance(stmt.iter, ast.Call)
                    and isinstance(stmt.iter.func, ast.Name)
                    and stmt.iter.func.id == "range"
                ):
                    rargs = stmt.iter.args
                    if len(rargs) == 1:
                        lifted, stop_s = self._emit_exec_expr(rargs[0], fallible=fallible)
                        for l in lifted:
                            out.append(f"{pad}{l}")
                        nat_var = f"_{var}_nat"
                        out.append(f"{pad}for {nat_var} in [0:Int.toNat ({stop_s})] do")
                        out.append(f"{pad}  let {lean_var} : Int := ({nat_var} : Int)")
                    elif len(rargs) == 2:
                        l1, start_s = self._emit_exec_expr(rargs[0], fallible=fallible)
                        l2, stop_s = self._emit_exec_expr(rargs[1], fallible=fallible)
                        for l in l1 + l2:
                            out.append(f"{pad}{l}")
                        off_var = f"_{var}_off"
                        out.append(
                            f"{pad}for {off_var} in [0:Int.toNat (({stop_s}) - ({start_s}))] do"
                        )
                        out.append(
                            f"{pad}  let {lean_var} : Int := ({start_s}) + ({off_var} : Int)"
                        )
                    else:
                        raise TranspileError("range() with step is not supported in py2lean.")
                else:
                    lifted, iter_s = self._emit_exec_expr(stmt.iter, fallible=fallible)
                    for l in lifted:
                        out.append(f"{pad}{l}")
                    out.append(f"{pad}for {lean_var} in {iter_s} do")
                body_lines = self._emit_do_block(
                    stmt.body,
                    indent=indent + 2,
                    defined_vars=loop_vars,
                    fallible=fallible,
                    ret_is_opt=ret_is_opt,
                )
                out.extend(body_lines or [f"{pad}  pure ()"])
            elif isinstance(stmt, ast.While):
                variant_expr, clean_body = _extract_variant_expr(stmt.body)
                cond_str = self._emit_pure_expr(stmt.test)
                if variant_expr is not None:
                    self.uses_intrinsic = True
                    meas_str = self._emit_pure_expr(variant_expr)
                    out.append(f"{pad}while {cond_str}")
                    out.append(f"{pad}  decreasing Int.toNat ({meas_str})")
                    out.append(f"{pad}do")
                else:
                    out.append(f"{pad}while {cond_str} do")
                body_lines = self._emit_do_block(
                    clean_body,
                    indent=indent + 2,
                    defined_vars=set(defined_vars),
                    fallible=fallible,
                    ret_is_opt=ret_is_opt,
                )
                out.extend(body_lines or [f"{pad}  pure ()"])
            elif isinstance(stmt, ast.Match):
                if (
                    not fallible
                    and isinstance(stmt.subject, ast.Subscript)
                    and not isinstance(stmt.subject.slice, ast.Slice)
                ):
                    base_s = self._emit_pure_expr(stmt.subject.value)
                    idx_s = self._emit_pure_expr(stmt.subject.slice)
                    out.append(f"{pad}match ({base_s})[Int.toNat ({idx_s})]? with")
                    saved_types = dict(self.local_types)
                    all_arms_return = all(
                        bool(c.body) and isinstance(c.body[-1], ast.Return) for c in stmt.cases
                    )
                    for case in stmt.cases:
                        self.local_types = dict(saved_types)
                        pat_str, bound_types = self._emit_match_pattern(case.pattern)
                        self.local_types.update(bound_types)
                        arm_vars = set(defined_vars) | set(bound_types.keys())
                        out.append(f"{pad}| some ({pat_str}) =>")
                        arm_lines = self._emit_do_block(
                            case.body,
                            indent=indent + 2,
                            defined_vars=arm_vars,
                            fallible=fallible,
                            ret_is_opt=ret_is_opt,
                        )
                        out.extend(arm_lines or [f"{pad}  pure ()"])
                    self.local_types = saved_types
                    out.append(f"{pad}| none =>")
                    out.append(f"{pad}  return false" if all_arms_return else f"{pad}  pure ()")
                else:
                    lifted, subj_s = self._emit_exec_expr(stmt.subject, fallible=fallible)
                    for l in lifted:
                        out.append(f"{pad}{l}")
                    out.append(f"{pad}match {subj_s} with")
                    saved_types = dict(self.local_types)
                    for case in stmt.cases:
                        self.local_types = dict(saved_types)
                        pat_str, bound_types = self._emit_match_pattern(case.pattern)
                        self.local_types.update(bound_types)
                        arm_vars = set(defined_vars) | set(bound_types.keys())
                        out.append(f"{pad}| {pat_str} =>")
                        arm_lines = self._emit_do_block(
                            case.body,
                            indent=indent + 2,
                            defined_vars=arm_vars,
                            fallible=fallible,
                            ret_is_opt=ret_is_opt,
                        )
                        out.extend(arm_lines or [f"{pad}  pure ()"])
                    self.local_types = saved_types
            elif isinstance(stmt, ast.Break):
                out.append(f"{pad}break")
            elif isinstance(stmt, ast.Continue):
                out.append(f"{pad}continue")
            else:
                raise TranspileError(f"Unsupported statement in py2lean: {ast.dump(stmt)}")
        return out

    def _emit_match_pattern(self, pat: ast.pattern) -> tuple[str, dict[str, str]]:
        if isinstance(pat, ast.MatchAs):
            if pat.pattern is None:
                if pat.name is None:
                    return "_", {}
                return _lean_ident(pat.name), {pat.name: "unknown"}
            sub_s, sub_types = self._emit_match_pattern(pat.pattern)
            if pat.name is None:
                return sub_s, sub_types
            sub_types[pat.name] = "unknown"
            return f"{_lean_ident(pat.name)}@{sub_s}", sub_types
        if isinstance(pat, ast.MatchValue):
            return self._emit_pure_expr(pat.value), {}
        if isinstance(pat, ast.MatchSingleton):
            if pat.value is True:
                return "true", {}
            if pat.value is False:
                return "false", {}
            return "none", {}
        if isinstance(pat, ast.MatchOr):
            parts: list[str] = []
            bound: dict[str, str] = {}
            for sub in pat.patterns:
                ps, bt = self._emit_match_pattern(sub)
                parts.append(ps)
                bound.update(bt)
            return " | ".join(parts), bound
        if isinstance(pat, ast.MatchClass) and isinstance(pat.cls, ast.Name):
            cls_name = pat.cls.id
            ctor = (
                f"{self.variant_to_sum[cls_name]}.{cls_name}"
                if cls_name in self.variant_to_sum
                else f"{cls_name}.mk"
            )
            fields = self.dataclass_fields.get(cls_name, [])
            field_heads = self.dataclass_field_heads.get(cls_name, {})
            if not fields:
                return ctor, {}
            kw_map = dict(zip(pat.kwd_attrs, pat.kwd_patterns))
            pat_parts: list[str] = []
            bound = {}
            for idx, (fname, _, _) in enumerate(fields):
                sub_pat: ast.pattern | None = None
                if idx < len(pat.patterns):
                    sub_pat = pat.patterns[idx]
                elif fname in kw_map:
                    sub_pat = kw_map[fname]
                if sub_pat is None:
                    pat_parts.append("_")
                else:
                    ps, bt = self._emit_match_pattern(sub_pat)
                    if isinstance(sub_pat, ast.MatchAs) and sub_pat.pattern is None and sub_pat.name is not None:
                        bt[sub_pat.name] = field_heads.get(fname, "unknown")
                    bound.update(bt)
                    pat_parts.append(f"({ps})" if " " in ps else ps)
            return f"{ctor} " + " ".join(pat_parts), bound
        raise TranspileError(f"Unsupported match pattern in py2lean: {ast.dump(pat)}")

    def _emit_raise_exc(self, exc: ast.expr | None) -> str:
        self.uses_pycompat = True
        if exc is None:
            return "PyError.valueError"
        if isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name):
            return PY_ERROR_MAP.get(exc.func.id, "PyError.valueError")
        if isinstance(exc, ast.Name):
            return PY_ERROR_MAP.get(exc.id, "PyError.valueError")
        return "PyError.valueError"

    def _emit_exec_expr(self, expr: ast.expr, *, fallible: bool) -> tuple[list[str], str]:
        """Emit an executable expression, lifting any `Except PyError` subcalls left-to-right."""
        if not fallible:
            return [], self._emit_pure_expr(expr)

        if isinstance(expr, ast.Constant):
            return [], self._emit_constant(expr)
        if isinstance(expr, ast.Name):
            return [], expr.id
        if isinstance(expr, ast.Attribute):
            l, base = self._emit_exec_expr(expr.value, fallible=True)
            return l, f"{base}.{expr.attr}"
        if isinstance(expr, ast.List):
            lifted: list[str] = []
            elts: list[str] = []
            for e in expr.elts:
                le, se = self._emit_exec_expr(e, fallible=True)
                lifted.extend(le)
                elts.append(se)
            return lifted, "#[" + ", ".join(elts) + "]"
        if isinstance(expr, ast.Tuple):
            lifted = []
            elts = []
            for e in expr.elts:
                le, se = self._emit_exec_expr(e, fallible=True)
                lifted.extend(le)
                elts.append(se)
            return lifted, "(" + ", ".join(elts) + ")"
        if isinstance(expr, ast.Subscript):
            if isinstance(expr.slice, ast.Slice):
                self.uses_pycompat = True
                l1, base = self._emit_exec_expr(expr.value, fallible=True)
                lifted = list(l1)
                if expr.slice.lower is None:
                    lo_s = "none"
                else:
                    l2, s2 = self._emit_exec_expr(expr.slice.lower, fallible=True)
                    lifted.extend(l2)
                    lo_s = f"(some ({s2}))"
                if expr.slice.upper is None:
                    hi_s = "none"
                else:
                    l3, s3 = self._emit_exec_expr(expr.slice.upper, fallible=True)
                    lifted.extend(l3)
                    hi_s = f"(some ({s3}))"
                return lifted, f"(pySlice {base} {lo_s} {hi_s})"
            self.uses_pycompat = True
            l1, base = self._emit_exec_expr(expr.value, fallible=True)
            l2, idx = self._emit_exec_expr(expr.slice, fallible=True)
            tmp = self._fresh_tmp()
            return [*l1, *l2, f"let {tmp} ← pyGet {base} ({idx})"], tmp
        if isinstance(expr, ast.BinOp):
            l1, left = self._emit_exec_expr(expr.left, fallible=True)
            l2, right = self._emit_exec_expr(expr.right, fallible=True)
            if isinstance(expr.op, ast.FloorDiv):
                self.uses_pycompat = True
                tmp = self._fresh_tmp()
                return [*l1, *l2, f"let {tmp} ← pyDiv ({left}) ({right})"], tmp
            if isinstance(expr.op, ast.Mod):
                self.uses_pycompat = True
                tmp = self._fresh_tmp()
                return [*l1, *l2, f"let {tmp} ← pyMod ({left}) ({right})"], tmp
            if isinstance(expr.op, ast.Add) and (
                self._is_concat_expr(expr.left) or self._is_concat_expr(expr.right)
            ):
                return [*l1, *l2], f"({left} ++ {right})"
            sym = self._binop_symbol(expr.op)
            return [*l1, *l2], f"({left} {sym} {right})"
        if isinstance(expr, ast.UnaryOp):
            l1, operand = self._emit_exec_expr(expr.operand, fallible=True)
            if isinstance(expr.op, ast.USub):
                return l1, f"(-({operand}))"
            if isinstance(expr.op, ast.UAdd):
                return l1, operand
            if isinstance(expr.op, ast.Not):
                return l1, f"(!({operand}))"
            raise TranspileError(f"Unsupported unary op: {ast.dump(expr.op)}")
        if isinstance(expr, ast.BoolOp):
            op = "&&" if isinstance(expr.op, ast.And) else "||"
            lifted = []
            parts = []
            for v in expr.values:
                lv, sv = self._emit_exec_expr(v, fallible=True)
                lifted.extend(lv)
                parts.append(f"({sv})")
            return lifted, "(" + f" {op} ".join(parts) + ")"
        if isinstance(expr, ast.Compare):
            lifted = []
            l0, prev = self._emit_exec_expr(expr.left, fallible=True)
            lifted.extend(l0)
            comps: list[str] = []
            for cmp_op, comp in zip(expr.ops, expr.comparators):
                lc, cur = self._emit_exec_expr(comp, fallible=True)
                lifted.extend(lc)
                comps.append(self._emit_bool_compare(prev, cmp_op, cur))
                prev = cur
            return lifted, "(" + " && ".join(comps) + ")"
        if isinstance(expr, ast.IfExp):
            l1, cond = self._emit_exec_expr(expr.test, fallible=True)
            l2, then_s = self._emit_exec_expr(expr.body, fallible=True)
            l3, else_s = self._emit_exec_expr(expr.orelse, fallible=True)
            return [*l1, *l2, *l3], f"(if {cond} then {then_s} else {else_s})"
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute) and expr.func.attr == "copy" and not expr.args:
                return self._emit_exec_expr(expr.func.value, fallible=True)
            lifted = []
            args: list[str] = []
            for a in expr.args:
                la, sa = self._emit_exec_expr(a, fallible=True)
                lifted.extend(la)
                args.append(sa)
            if isinstance(expr.func, ast.Name):
                fname = expr.func.id
                if fname in self.class_defs:
                    kw_vals: dict[str, str] = {}
                    for kw in expr.keywords:
                        if kw.arg is not None:
                            lk, sk = self._emit_exec_expr(kw.value, fallible=True)
                            lifted.extend(lk)
                            kw_vals[kw.arg] = sk
                    return lifted, self._emit_ctor_call(fname, args, kw_vals)
                if fname in self.effects and self.effects[fname].is_fallible:
                    target = f"{fname}_spec" if self.options.emit_spec_suffix else fname
                    tmp = self._fresh_tmp()
                    call_args = " ".join(f"({a})" for a in args)
                    return [*lifted, f"let {tmp} ← {target} {call_args}"], tmp
                return lifted, self._emit_named_call(fname, args, in_prop=False)
            l0, fstr = self._emit_exec_expr(expr.func, fallible=True)
            call_args = " ".join(f"({a})" for a in args)
            return [*l0, *lifted], f"({fstr} {call_args})"
        return [], self._emit_pure_expr(expr)

    def _emit_pure_expr(self, expr: ast.expr) -> str:
        if isinstance(expr, ast.Constant):
            return self._emit_constant(expr)
        if isinstance(expr, ast.Name):
            return _lean_ident(expr.id)
        if isinstance(expr, ast.Attribute):
            return f"{self._emit_pure_expr(expr.value)}.{_lean_ident(expr.attr)}"
        if isinstance(expr, ast.List):
            return "#[" + ", ".join(self._emit_pure_expr(e) for e in expr.elts) + "]"
        if isinstance(expr, ast.Tuple):
            return "(" + ", ".join(self._emit_pure_expr(e) for e in expr.elts) + ")"
        if isinstance(expr, ast.Subscript):
            base = self._emit_pure_expr(expr.value)
            if isinstance(expr.slice, ast.Slice):
                self.uses_pycompat = True
                lo_s = "none" if expr.slice.lower is None else f"(some ({self._emit_pure_expr(expr.slice.lower)}))"
                hi_s = "none" if expr.slice.upper is None else f"(some ({self._emit_pure_expr(expr.slice.upper)}))"
                return f"(pySlice {base} {lo_s} {hi_s})"
            idx = self._emit_pure_expr(expr.slice)
            return f"({base}[Int.toNat ({idx})]!)"
        if isinstance(expr, ast.BinOp):
            left = self._emit_pure_expr(expr.left)
            right = self._emit_pure_expr(expr.right)
            if isinstance(expr.op, ast.FloorDiv):
                return f"Int.fdiv ({left}) ({right})"
            if isinstance(expr.op, ast.Mod):
                return f"Int.fmod ({left}) ({right})"
            if isinstance(expr.op, ast.Add) and (
                self._is_concat_expr(expr.left) or self._is_concat_expr(expr.right)
            ):
                return f"({left} ++ {right})"
            sym = self._binop_symbol(expr.op)
            return f"({left} {sym} {right})"
        if isinstance(expr, ast.UnaryOp):
            operand = self._emit_pure_expr(expr.operand)
            if isinstance(expr.op, ast.USub):
                return f"(-({operand}))"
            if isinstance(expr.op, ast.UAdd):
                return operand
            if isinstance(expr.op, ast.Not):
                return f"(!({operand}))"
            raise TranspileError(f"Unsupported unary op: {ast.dump(expr.op)}")
        if isinstance(expr, ast.BoolOp):
            op = "&&" if isinstance(expr.op, ast.And) else "||"
            return "(" + f" {op} ".join(f"({self._emit_pure_expr(v)})" for v in expr.values) + ")"
        if isinstance(expr, ast.Compare):
            prev = self._emit_pure_expr(expr.left)
            comps: list[str] = []
            for cmp_op, comp in zip(expr.ops, expr.comparators):
                cur = self._emit_pure_expr(comp)
                comps.append(self._emit_bool_compare(prev, cmp_op, cur))
                prev = cur
            return "(" + " && ".join(comps) + ")"
        if isinstance(expr, ast.IfExp):
            c = self._emit_pure_expr(expr.test)
            t = self._emit_pure_expr(expr.body)
            e = self._emit_pure_expr(expr.orelse)
            return f"(if {c} then {t} else {e})"
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute) and expr.func.attr == "copy" and not expr.args:
                return self._emit_pure_expr(expr.func.value)
            if isinstance(expr.func, ast.Name):
                fname = expr.func.id
                args = [self._emit_pure_expr(a) for a in expr.args]
                if fname in self.class_defs:
                    kw_vals = {
                        kw.arg: self._emit_pure_expr(kw.value)
                        for kw in expr.keywords
                        if kw.arg is not None
                    }
                    return self._emit_ctor_call(fname, args, kw_vals)
                return self._emit_named_call(fname, args, in_prop=False)
            args = [self._emit_pure_expr(a) for a in expr.args]
            fstr = self._emit_pure_expr(expr.func)
            return f"({fstr} " + " ".join(f"({a})" for a in args) + ")"
        if isinstance(expr, ast.Lambda):
            bvars = " ".join(a.arg for a in expr.args.args)
            return f"(fun {bvars} => {self._emit_pure_expr(expr.body)})"
        raise TranspileError(f"Unsupported pure expression: {ast.dump(expr)}")

    def _emit_prop_expr(self, expr: ast.expr, rename: dict[str, str]) -> str:
        """Emit a Lean `Prop` expression for `@requires`, `@ensures`, `@inductive`, `@spec`."""
        if isinstance(expr, ast.Constant):
            if expr.value is True:
                return "True"
            if expr.value is False:
                return "False"
            return self._emit_constant(expr)
        if isinstance(expr, ast.Name):
            return _lean_ident(rename.get(expr.id, expr.id))
        if isinstance(expr, ast.Attribute):
            return f"{self._emit_prop_term(expr.value, rename)}.{_lean_ident(expr.attr)}"
        if isinstance(expr, ast.BoolOp):
            op = "∧" if isinstance(expr.op, ast.And) else "∨"
            parts = [self._emit_prop_expr(v, rename) for v in expr.values]
            return "(" + f" {op} ".join(parts) + ")"
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, (ast.BitAnd, ast.BitOr)):
            op = "∧" if isinstance(expr.op, ast.BitAnd) else "∨"
            return f"({self._emit_prop_expr(expr.left, rename)} {op} {self._emit_prop_expr(expr.right, rename)})"
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.Not, ast.Invert)):
            return f"(¬ {self._emit_prop_expr(expr.operand, rename)})"
        if isinstance(expr, ast.Compare):
            prev = self._emit_prop_term(expr.left, rename)
            comps: list[str] = []
            for cmp_op, comp in zip(expr.ops, expr.comparators):
                cur = self._emit_prop_term(comp, rename)
                comps.append(self._emit_prop_compare(prev, cmp_op, cur))
                prev = cur
            return "(" + " ∧ ".join(comps) + ")"
        if isinstance(expr, ast.IfExp):
            cond_s = self._emit_prop_expr(expr.test, rename)
            body_s = self._emit_prop_expr(expr.body, rename)
            else_s = self._emit_prop_expr(expr.orelse, rename)
            return f"(if {cond_s} then {body_s} else {else_s})"
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            fname = expr.func.id
            if fname == "implies" and len(expr.args) == 2:
                return f"({self._emit_prop_expr(expr.args[0], rename)} → {self._emit_prop_expr(expr.args[1], rename)})"
            if fname == "iff" and len(expr.args) == 2:
                return f"({self._emit_prop_expr(expr.args[0], rename)} ↔ {self._emit_prop_expr(expr.args[1], rename)})"
            if fname in {"forall", "exists"} and len(expr.args) >= 2 and isinstance(expr.args[-1], ast.Lambda):
                q = "∀" if fname == "forall" else "∃"
                types_ast = expr.args[:-1]
                lam = expr.args[-1]
                binders: list[str] = []
                inner_rename = dict(rename)
                for targ, larg in zip(types_ast, lam.args.args):
                    lean_t = _transpile_type(targ)
                    inner_rename[larg.arg] = larg.arg
                    binders.append(f"({larg.arg} : {lean_t})")
                body = self._emit_prop_expr(lam.body, inner_rename)
                return f"({q} {' '.join(binders)}, {body})"
            if fname in {"all", "any"} and len(expr.args) == 1 and isinstance(expr.args[0], ast.GeneratorExp):
                return self._emit_bounded_quantifier(fname, expr.args[0], rename)
            if fname in {"exists_in_range", "forall_in_range"} and len(expr.args) == 4:
                a_s = self._emit_prop_term(expr.args[0], rename)
                lo_s = self._emit_prop_term(expr.args[1], rename)
                hi_s = self._emit_prop_term(expr.args[2], rename)
                pred_arg = expr.args[3]
                if isinstance(pred_arg, ast.Lambda) and len(pred_arg.args.args) == 1:
                    pv = pred_arg.args.args[0].arg
                    inner = dict(rename)
                    inner[pv] = pv
                    p_s = f"(fun {pv} => {self._emit_prop_expr(pred_arg.body, inner)})"
                else:
                    p_s = self._emit_prop_term(pred_arg, rename)
                lean_fn = "SpecCore.ExistsInRange" if fname == "exists_in_range" else "SpecCore.ForallInRange"
                return f"({lean_fn} ({a_s}) (Int.toNat ({lo_s})) (Int.toNat ({hi_s})) {p_s})"
            args = [self._emit_prop_term(a, rename) for a in expr.args]
            rendered = self._emit_named_call(fname, args, in_prop=True)
            if self.func_returns.get(fname) == "bool":
                return f"({rendered} = true)"
            return rendered
        return self._emit_prop_term(expr, rename)

    def _emit_bounded_quantifier(
        self, kind: str, gen: ast.GeneratorExp, rename: dict[str, str]
    ) -> str:
        if len(gen.generators) != 1 or not isinstance(gen.generators[0].target, ast.Name):
            raise TranspileError("Only single-variable generator expressions are supported in all()/any().")
        comp = gen.generators[0]
        assert isinstance(comp.target, ast.Name)
        var = comp.target.id
        inner_rename = dict(rename)
        inner_rename[var] = var
        elt_s = self._emit_prop_expr(gen.elt, inner_rename)

        if (
            isinstance(comp.iter, ast.Call)
            and isinstance(comp.iter.func, ast.Name)
            and comp.iter.func.id == "range"
        ):
            rargs = comp.iter.args
            if len(rargs) == 1:
                lo_s = "0"
                hi_s = self._emit_prop_term(rargs[0], rename)
            elif len(rargs) == 2:
                lo_s = self._emit_prop_term(rargs[0], rename)
                hi_s = self._emit_prop_term(rargs[1], rename)
            else:
                raise TranspileError("range() with step is not supported inside all()/any().")
            if kind == "all":
                return f"(∀ ({var} : Int), ({lo_s}) ≤ {var} → {var} < ({hi_s}) → {elt_s})"
            return f"(∃ ({var} : Int), ({lo_s}) ≤ {var} ∧ {var} < ({hi_s}) ∧ {elt_s})"

        iter_s = self._emit_prop_term(comp.iter, rename)
        if kind == "all":
            return f"(∀ {var} ∈ ({iter_s}), {elt_s})"
        return f"(∃ {var} ∈ ({iter_s}), {elt_s})"

    def _emit_prop_term(self, expr: ast.expr, rename: dict[str, str]) -> str:
        """Emit a value term inside a `Prop` expression (e.g., arithmetic, indexing, calls)."""
        if isinstance(expr, ast.Constant):
            return self._emit_constant(expr)
        if isinstance(expr, ast.Name):
            return _lean_ident(rename.get(expr.id, expr.id))
        if isinstance(expr, ast.Attribute):
            return f"{self._emit_prop_term(expr.value, rename)}.{_lean_ident(expr.attr)}"
        if isinstance(expr, ast.List):
            return "#[" + ", ".join(self._emit_prop_term(e, rename) for e in expr.elts) + "]"
        if isinstance(expr, ast.Tuple):
            return "(" + ", ".join(self._emit_prop_term(e, rename) for e in expr.elts) + ")"
        if isinstance(expr, ast.Subscript):
            base = self._emit_prop_term(expr.value, rename)
            if isinstance(expr.slice, ast.Slice):
                self.uses_pycompat = True
                lo_s = "none" if expr.slice.lower is None else f"(some ({self._emit_prop_term(expr.slice.lower, rename)}))"
                hi_s = "none" if expr.slice.upper is None else f"(some ({self._emit_prop_term(expr.slice.upper, rename)}))"
                return f"(pySlice {base} {lo_s} {hi_s})"
            # Negative literal indexing like `xs[-1]` in pure contracts -> `xs[xs.size - 1]!`
            if (
                isinstance(expr.slice, ast.UnaryOp)
                and isinstance(expr.slice.op, ast.USub)
                and isinstance(expr.slice.operand, ast.Constant)
                and isinstance(expr.slice.operand.value, int)
            ):
                k = expr.slice.operand.value
                return f"({base}[{base}.size - {k}]!)"
            idx = self._emit_prop_term(expr.slice, rename)
            return f"({base}[Int.toNat ({idx})]!)"
        if isinstance(expr, ast.BinOp):
            left = self._emit_prop_term(expr.left, rename)
            right = self._emit_prop_term(expr.right, rename)
            if isinstance(expr.op, ast.FloorDiv):
                return f"(Int.fdiv ({left}) ({right}))"
            if isinstance(expr.op, ast.Mod):
                return f"(Int.fmod ({left}) ({right}))"
            if isinstance(expr.op, ast.Add) and (
                self._is_concat_expr(expr.left) or self._is_concat_expr(expr.right)
            ):
                return f"({left} ++ {right})"
            sym = self._binop_symbol(expr.op)
            return f"({left} {sym} {right})"
        if isinstance(expr, ast.UnaryOp):
            operand = self._emit_prop_term(expr.operand, rename)
            if isinstance(expr.op, ast.USub):
                return f"(-({operand}))"
            if isinstance(expr.op, ast.UAdd):
                return operand
            if isinstance(expr.op, ast.Not):
                return f"(!({operand}))"
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            fname = expr.func.id
            args = [self._emit_prop_term(a, rename) for a in expr.args]
            if fname in self.class_defs:
                kw_vals = {
                    kw.arg: self._emit_prop_term(kw.value, rename)
                    for kw in expr.keywords
                    if kw.arg is not None
                }
                return self._emit_ctor_call(fname, args, kw_vals)
            return self._emit_named_call(fname, args, in_prop=True)
        if isinstance(expr, ast.Lambda):
            bvars = " ".join(a.arg for a in expr.args.args)
            inner = dict(rename)
            for a in expr.args.args:
                inner[a.arg] = a.arg
            return f"(fun {bvars} => {self._emit_prop_term(expr.body, inner)})"
        return self._emit_prop_expr(expr, rename)

    def _emit_named_call(self, fname: str, args: list[str], *, in_prop: bool) -> str:
        # 1-to-1 `pyspec.predicates` -> `SpecCore` mapping
        if fname == "len" and len(args) == 1:
            return f"(({args[0]}).size : Int)"
        if fname == "min" and len(args) == 2:
            return f"(min ({args[0]}) ({args[1]}))"
        if fname == "max" and len(args) == 2:
            return f"(max ({args[0]}) ({args[1]}))"
        if fname == "abs" and len(args) == 1:
            return f"((Int.natAbs ({args[0]})) : Int)"
        if fname == "str" and len(args) == 1:
            return f"(toString ({args[0]}))"
        if fname == "sorted_list" and len(args) == 1:
            return f"(SpecCore.Sorted ({args[0]}))" if in_prop else f"(decide (SpecCore.Sorted ({args[0]})))"
        if fname == "sorted_range" and len(args) == 3:
            p = f"SpecCore.SortedRange ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]}))"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "strictly_sorted" and len(args) == 1:
            p = f"SpecCore.StrictlySorted ({args[0]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "strictly_sorted_range" and len(args) == 3:
            p = f"SpecCore.StrictlySortedRange ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]}))"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "partitioned" and len(args) == 4:
            p = f"SpecCore.Partitioned ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]})) (Int.toNat ({args[3]}))"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "perm" and len(args) == 2:
            p = f"SpecCore.Perm ({args[0]}) ({args[1]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "bag_eq" and len(args) == 2:
            p = f"SpecCore.BagEq ({args[0]}) ({args[1]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "all_unique" and len(args) == 1:
            p = f"SpecCore.AllUnique ({args[0]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "same_elems" and len(args) == 2:
            p = f"SpecCore.SameElems ({args[0]}) ({args[1]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "same_size" and len(args) == 2:
            p = f"SpecCore.SameSize ({args[0]}) ({args[1]})"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "eq_outside" and len(args) == 4:
            p = f"SpecCore.EqOutside ({args[0]}) ({args[1]}) (Int.toNat ({args[2]})) (Int.toNat ({args[3]}))"
            return f"({p})" if in_prop else f"(decide ({p}))"
        if fname == "sum_range" and len(args) == 3:
            return f"(SpecCore.SumRange ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]})))"
        if fname == "min_range" and len(args) == 3:
            return f"(SpecCore.MinRange ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]})))"
        if fname == "max_range" and len(args) == 3:
            return f"(SpecCore.MaxRange ({args[0]}) (Int.toNat ({args[1]})) (Int.toNat ({args[2]})))"
        if fname == "count_p" and len(args) == 4:
            return f"((SpecCore.CountP ({args[0]}) ({args[1]}) (Int.toNat ({args[2]})) (Int.toNat ({args[3]}))) : Int)"
        if fname == "first_index_of" and len(args) == 2:
            return f"((SpecCore.FirstIndexOf ({args[0]}) ({args[1]})).map (fun n => (n : Int)))"

        # Intra-module function call
        target = fname
        if fname in self.effects:
            eff = self.effects[fname]
            if not eff.is_ghost and not eff.is_inductive and eff.lean_target is None and not eff.is_contract_only:
                if self.options.emit_spec_suffix:
                    target = f"{fname}_spec"
        target = _lean_ident(target)
        if not args:
            return target
        return f"({target} " + " ".join(f"({a})" for a in args) + ")"

    def _emit_constant(self, expr: ast.Constant) -> str:
        val = expr.value
        if val is True:
            return "true"
        if val is False:
            return "false"
        if val is None:
            return "none"
        if isinstance(val, int):
            return f"({val} : Int)" if val < 0 else str(val)
        if isinstance(val, str):
            escaped = val.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
            return f'"{escaped}"'
        raise TranspileError(f"Unsupported constant literal: {val!r}")

    def _binop_symbol(self, op: ast.operator) -> str:
        if isinstance(op, ast.Add):
            return "+"
        if isinstance(op, ast.Sub):
            return "-"
        if isinstance(op, ast.Mult):
            return "*"
        if isinstance(op, ast.FloorDiv):
            return "//"
        if isinstance(op, ast.Mod):
            return "%"
        raise TranspileError(f"Unsupported binary operator: {type(op).__name__}")

    def _emit_bool_compare(self, lhs: str, op: ast.cmpop, rhs: str) -> str:
        if isinstance(op, ast.Eq):
            return f"(({lhs}) == ({rhs}))"
        if isinstance(op, ast.NotEq):
            return f"(({lhs}) != ({rhs}))"
        if isinstance(op, ast.Lt):
            return f"(decide (({lhs}) < ({rhs})))"
        if isinstance(op, ast.LtE):
            return f"(decide (({lhs}) ≤ ({rhs})))"
        if isinstance(op, ast.Gt):
            return f"(decide (({lhs}) > ({rhs})))"
        if isinstance(op, ast.GtE):
            return f"(decide (({lhs}) ≥ ({rhs})))"
        if isinstance(op, ast.Is):
            return f"(({lhs}) == ({rhs}))"
        if isinstance(op, ast.IsNot):
            return f"(({lhs}) != ({rhs}))"
        if isinstance(op, ast.In):
            return f"(({rhs}).contains ({lhs}))"
        if isinstance(op, ast.NotIn):
            return f"(!(({rhs}).contains ({lhs})))"
        raise TranspileError(f"Unsupported comparison operator: {type(op).__name__}")

    def _emit_prop_compare(self, lhs: str, op: ast.cmpop, rhs: str) -> str:
        if isinstance(op, ast.Eq):
            return f"(({lhs}) = ({rhs}))"
        if isinstance(op, ast.NotEq):
            return f"(({lhs}) ≠ ({rhs}))"
        if isinstance(op, ast.Lt):
            return f"(({lhs}) < ({rhs}))"
        if isinstance(op, ast.LtE):
            return f"(({lhs}) ≤ ({rhs}))"
        if isinstance(op, ast.Gt):
            return f"(({lhs}) > ({rhs}))"
        if isinstance(op, ast.GtE):
            return f"(({lhs}) ≥ ({rhs}))"
        if isinstance(op, ast.Is):
            return f"(({lhs}) = ({rhs}))"
        if isinstance(op, ast.IsNot):
            return f"(({lhs}) ≠ ({rhs}))"
        if isinstance(op, ast.In):
            return f"(({lhs}) ∈ ({rhs}))"
        if isinstance(op, ast.NotIn):
            return f"(({lhs}) ∉ ({rhs}))"
        raise TranspileError(f"Unsupported comparison operator: {type(op).__name__}")


def _emit_via_verified_core(tree: ast.Module, *, namespace: str | None) -> str:
    """Lower `tree` via the Lean-verified 3-layer pipeline (`ast_lower -> transpiler_core -> lean_printer`)."""
    py_mod = lower_module_strict(tree, module_name=namespace or "")
    lean_mod = _transpile_pyir_module(py_mod)
    return print_module(lean_mod)


def transpile_verified_source(
    source: str,
    *,
    namespace: str | None = None,
    run_stage1: bool = True,
) -> str:
    """Validate `source` and emit Lean 4 strictly through the Lean-verified `transpiler_core`."""
    return transpile_source(
        source,
        namespace=namespace,
        run_stage1=run_stage1,
        backend="verified",
    )


def transpile_verified_file(
    file_path: str | Path,
    *,
    namespace: str | None = None,
    run_stage1: bool = True,
) -> str:
    """Validate and transpile `file_path` strictly through the Lean-verified `transpiler_core`."""
    return transpile_file(
        file_path,
        namespace=namespace,
        run_stage1=run_stage1,
        backend="verified",
    )


def transpile_source(
    source: str,
    *,
    namespace: str | None = None,
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "legacy",
) -> str:
    """Validate `source` with the two-stage checker and deterministically emit Lean 4 code.

    `backend`:
      - `"verified"`: strictly use `ast_lower -> transpiler_core -> lean_printer` (fails if
        source uses Slice 2 constructs outside verified `PyIR`).
      - `"auto"`: route through the verified 3-layer core whenever the module fits in `PyIR`,
        falling back to `_LeanEmitter` only for Slice 2 features (contracts, ADTs, `while`, etc.).
      - `"legacy"`: always use `_LeanEmitter` (preserves exact formatting of existing specs).
    """
    check = check_source(source, run_stage1=run_stage1)
    if not check.ok:
        formatted = "\n".join(str(e) for e in check.all_errors)
        raise TranspileError(f"Checker rejected Python source:\n{formatted}")
    tree = ast.parse(source)
    if backend == "verified":
        if not emit_spec_suffix:
            raise TranspileError("Verified core backend currently requires `emit_spec_suffix=True`.")
        try:
            return _emit_via_verified_core(tree, namespace=namespace)
        except LowerError as exc:
            raise TranspileError(f"Verified core backend rejected source: {exc}") from exc
    if backend == "auto" and emit_spec_suffix:
        try:
            return _emit_via_verified_core(tree, namespace=namespace)
        except LowerError:
            pass
    emitter = _LeanEmitter(
        tree,
        check.effects,
        TranspileOptions(namespace=namespace, emit_spec_suffix=emit_spec_suffix),
    )
    return emitter.emit()


def transpile_file(
    file_path: str | Path,
    *,
    namespace: str | None = None,
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "legacy",
) -> str:
    """Validate and transpile a `.py` specification file to Lean 4 source code."""
    path = Path(file_path)
    check = check_file(path, run_stage1=run_stage1)
    if not check.ok:
        formatted = "\n".join(str(e) for e in check.all_errors)
        raise TranspileError(f"Checker rejected {path}:\n{formatted}")
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source)
    if backend == "verified":
        if not emit_spec_suffix:
            raise TranspileError("Verified core backend currently requires `emit_spec_suffix=True`.")
        try:
            return _emit_via_verified_core(tree, namespace=namespace)
        except LowerError as exc:
            raise TranspileError(f"Verified core backend rejected {path}: {exc}") from exc
    if backend == "auto" and emit_spec_suffix:
        try:
            return _emit_via_verified_core(tree, namespace=namespace)
        except LowerError:
            pass
    emitter = _LeanEmitter(
        tree,
        check.effects,
        TranspileOptions(namespace=namespace, emit_spec_suffix=emit_spec_suffix),
    )
    return emitter.emit()


def transpile_ast_unchecked(
    source: str,
    *,
    namespace: str | None = None,
    emit_spec_suffix: bool = True,
) -> tuple[str, list[CheckError]]:
    """Run Stage 2 AST check only (fast path for tests) and emit Lean 4 if valid."""
    errors, effects = check_ast(source)
    if errors:
        return "", errors
    tree = ast.parse(source)
    emitter = _LeanEmitter(
        tree,
        effects,
        TranspileOptions(namespace=namespace, emit_spec_suffix=emit_spec_suffix),
    )
    return emitter.emit(), []
