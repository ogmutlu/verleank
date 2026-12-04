"""Two-stage static checker for the strict `pyspec` Python subset.

Stage 1 wraps Astral's `ty` (default, with `mypy` and `pyright` also supported) to resolve
types, check overloads/generics, and enforce soundness rules (`missing-type-argument`,
`unsound-assignment`, `unsound-return`, `blanket-ignore-comment`, etc.).

Stage 2 is a small, conservative, auditable AST checker enforcing:
1. Allowed type subset (`int`, `bool`, `str`, `list[T]`, `dict[K, V]`, `tuple[...]`,
   `Optional[T]`, `@dataclass(frozen=True)`, `Prop`, `PropLike`).
2. Soundness lockdown: bans `Any`, `cast`, `eval`/`exec`/`compile`/`__import__`,
   `setattr`/`getattr`/`delattr`, mutable globals, dynamic attribute writes,
   `global`/`nonlocal`, `*args`/`**kwargs`, and `int`/`bool` conflation.
3. Single-ownership / no-aliasing on mutable containers (`list`/`dict`): direct assignment
   `b = a` moves ownership (invalidating `a`) unless `.copy()` is used; passing the same
   mutable container twice to a call is rejected.
4. Strict positivity of `@inductive` predicate rules.
5. Conservative effect inference (`is_fallible`, `uses_pycompat`) for `py2lean`.
"""

from __future__ import annotations

import ast
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

BANNED_CALLS: frozenset[str] = frozenset(
    {
        "eval",
        "exec",
        "compile",
        "__import__",
        "setattr",
        "getattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "open",
        "input",
        "cast",
        "breakpoint",
        "execfile",
    }
)

BANNED_TYPES: frozenset[str] = frozenset({"Any", "object", "float", "set", "frozenset", "bytearray"})

ALLOWED_BASE_TYPES: frozenset[str] = frozenset({"int", "bool", "str", "None", "Prop", "PropLike"})

ALLOWED_GENERIC_BASES: frozenset[str] = frozenset(
    {"list", "dict", "tuple", "Optional", "Sequence", "Multiset", "MathSet", "Seq", "Callable"}
)

PURE_PREDICATE_CALLS: frozenset[str] = frozenset(
    {
        "sorted_list",
        "sorted_range",
        "strictly_sorted",
        "strictly_sorted_range",
        "partitioned",
        "perm",
        "bag_eq",
        "all_unique",
        "same_elems",
        "same_size",
        "eq_outside",
        "sum_range",
        "min_range",
        "max_range",
        "count_p",
        "exists_in_range",
        "forall_in_range",
        "first_index_of",
        "forall",
        "exists",
        "implies",
        "iff",
        "len",
        "min",
        "max",
        "abs",
        "str",
        "range",
        "invariant",
        "variant",
    }
)

MUTABLE_CONTAINER_BASES: frozenset[str] = frozenset({"list", "dict"})

PYSPEC_DECORATORS: frozenset[str] = frozenset(
    {"requires", "ensures", "spec", "inductive", "rule", "lean_spec", "strategy"}
)


@dataclass(frozen=True)
class CheckError:
    """Single diagnostic produced by Stage 1 or Stage 2 checking."""

    code: str
    message: str
    line: int = 0
    col: int = 0

    def __str__(self) -> str:
        loc = f"line {self.line}" if self.line > 0 else "module"
        return f"[{self.code}] ({loc}): {self.message}"


@dataclass(frozen=True)
class FunctionEffects:
    """Inferred purity, PyCompat dependency, and authoring mode for a function."""

    name: str
    is_fallible: bool
    uses_pycompat: bool
    is_contract_only: bool
    is_ghost: bool
    is_inductive: bool
    lean_target: str | None = None


@dataclass
class CheckResult:
    """Combined Stage 1 + Stage 2 verification report."""

    stage1_errors: list[CheckError] = field(default_factory=list)
    stage2_errors: list[CheckError] = field(default_factory=list)
    effects: dict[str, FunctionEffects] = field(default_factory=dict)

    @property
    def ok(self) -> bool:
        return not self.stage1_errors and not self.stage2_errors

    @property
    def all_errors(self) -> list[CheckError]:
        return [*self.stage1_errors, *self.stage2_errors]


def _decorator_name(dec: ast.expr) -> str | None:
    if isinstance(dec, ast.Name):
        return dec.id
    if isinstance(dec, ast.Attribute):
        return dec.attr
    if isinstance(dec, ast.Call):
        return _decorator_name(dec.func)
    return None


def _is_frozen_dataclass_decorator(dec: ast.expr) -> bool:
    if not isinstance(dec, ast.Call):
        return False
    name = _decorator_name(dec.func)
    if name != "dataclass":
        return False
    for kw in dec.keywords:
        if kw.arg == "frozen" and isinstance(kw.value, ast.Constant) and kw.value.value is True:
            return True
    return False


def _type_head(ann: ast.expr | None) -> str | None:
    if ann is None:
        return None
    if isinstance(ann, ast.Name):
        return ann.id
    if isinstance(ann, ast.Constant) and ann.value is None:
        return "None"
    if isinstance(ann, ast.Subscript):
        return _type_head(ann.value)
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        return "Union"
    if isinstance(ann, ast.Attribute):
        return ann.attr
    return None


def _is_mutable_type(ann: ast.expr | None) -> bool:
    head = _type_head(ann)
    return head in MUTABLE_CONTAINER_BASES


def _is_copy_expr(expr: ast.expr) -> bool:
    """True when `expr` constructs a fresh independent copy (`.copy()`, `list(...)`, `xs[:]`)."""
    if isinstance(expr, ast.Call):
        if isinstance(expr.func, ast.Attribute) and expr.func.attr == "copy":
            return True
        if isinstance(expr.func, ast.Name) and expr.func.id in {"list", "dict"}:
            return True
    if isinstance(expr, ast.Subscript) and isinstance(expr.slice, ast.Slice):
        return True
    return False


def _is_ellipsis_body(body: list[ast.stmt]) -> bool:
    stmts = list(body)
    if (
        stmts
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and isinstance(stmts[0].value.value, str)
    ):
        stmts = stmts[1:]
    return (
        len(stmts) == 1
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and stmts[0].value.value is Ellipsis
    )


def _find_lean_target(fn: ast.FunctionDef) -> str | None:
    for dec in fn.decorator_list:
        if isinstance(dec, ast.Call) and _decorator_name(dec.func) == "lean_spec":
            if (
                dec.args
                and isinstance(dec.args[0], ast.Constant)
                and isinstance(dec.args[0].value, str)
            ):
                return dec.args[0].value
    return None


def _is_type_alias_ann(ann: ast.expr) -> bool:
    if isinstance(ann, ast.Name) and ann.id == "TypeAlias":
        return True
    if isinstance(ann, ast.Attribute) and ann.attr == "TypeAlias":
        return True
    return False


def _extract_union_variants(expr: ast.expr) -> list[str] | None:
    if isinstance(expr, ast.Name):
        return [expr.id]
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr):
        left = _extract_union_variants(expr.left)
        right = _extract_union_variants(expr.right)
        if left is not None and right is not None:
            return left + right
    if (
        isinstance(expr, ast.Subscript)
        and isinstance(expr.value, ast.Name)
        and expr.value.id == "Union"
        and isinstance(expr.slice, ast.Tuple)
    ):
        out: list[str] = []
        for elt in expr.slice.elts:
            sub = _extract_union_variants(elt)
            if sub is None:
                return None
            out.extend(sub)
        return out
    return None


def _tuple_return_heads(ann: ast.expr | None) -> list[str]:
    if (
        isinstance(ann, ast.Subscript)
        and isinstance(ann.value, ast.Name)
        and ann.value.id == "tuple"
        and isinstance(ann.slice, ast.Tuple)
    ):
        return [_type_head(e) or "unknown" for e in ann.slice.elts]
    return []


class _Stage2Analyzer:
    """Conservative AST checker for a single Python specification module."""

    def __init__(self, tree: ast.Module) -> None:
        self.tree = tree
        self.errors: list[CheckError] = []
        self.dataclasses: set[str] = set()
        self.dataclass_fields: dict[str, dict[str, str]] = {}
        self.dataclass_field_order: dict[str, list[str]] = {}
        self.sum_types: dict[str, list[str]] = {}
        self.variant_to_sum: dict[str, str] = {}
        self.func_defs: dict[str, ast.FunctionDef] = {}
        self.func_returns: dict[str, str] = {}
        self.func_return_tuples: dict[str, list[str]] = {}
        self.const_types: dict[str, str] = {}

    def _err(self, code: str, msg: str, node: ast.AST) -> None:
        self.errors.append(
            CheckError(
                code=code,
                message=msg,
                line=getattr(node, "lineno", 0),
                col=getattr(node, "col_offset", 0),
            )
        )

    def run(self) -> tuple[list[CheckError], dict[str, FunctionEffects]]:
        self._collect_top_level()
        self._check_imports_and_globals()
        for fn in self.func_defs.values():
            self._check_function(fn)
        effects = self._infer_effects()
        return self.errors, effects

    def _collect_top_level(self) -> None:
        # Pass 1: register all frozen dataclass names, sum-type aliases, and function signatures
        # so forward/recursive references between ADT variants and sum types validate cleanly.
        class_nodes: list[ast.ClassDef] = []
        alias_nodes: list[tuple[str, ast.expr, ast.AST]] = []

        for stmt in self.tree.body:
            if isinstance(stmt, ast.ClassDef):
                if not any(_is_frozen_dataclass_decorator(d) for d in stmt.decorator_list):
                    self._err(
                        "E_SOUNDNESS",
                        f"Class '{stmt.name}' must be decorated with @dataclass(frozen=True).",
                        stmt,
                    )
                self.dataclasses.add(stmt.name)
                class_nodes.append(stmt)
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and _is_type_alias_ann(stmt.annotation)
                and stmt.value is not None
            ):
                alias_nodes.append((stmt.target.id, stmt.value, stmt))
            elif isinstance(stmt, ast.FunctionDef):
                self.func_defs[stmt.name] = stmt
                ret_head = _type_head(stmt.returns)
                self.func_returns[stmt.name] = ret_head or "unknown"
                self.func_return_tuples[stmt.name] = _tuple_return_heads(stmt.returns)
            elif isinstance(stmt, ast.AsyncFunctionDef):
                self._err("E_CONTROL_FLOW", "Async functions are not supported in pyspec.", stmt)

        # Register sum-type aliases before checking dataclass field annotations
        for alias_name, rhs_expr, node in alias_nodes:
            variants = _extract_union_variants(rhs_expr)
            if variants is None or len(variants) == 0:
                self._err(
                    "E_TYPE",
                    f"TypeAlias '{alias_name}' must be a union of @dataclass(frozen=True) variants.",
                    node,
                )
                continue
            bad = [v for v in variants if v not in self.dataclasses]
            if bad:
                self._err(
                    "E_TYPE",
                    f"TypeAlias '{alias_name}' references non-dataclass variant(s): {', '.join(bad)}.",
                    node,
                )
                continue
            if len(set(variants)) != len(variants):
                self._err(
                    "E_TYPE",
                    f"TypeAlias '{alias_name}' contains duplicate variants.",
                    node,
                )
                continue
            for v in variants:
                if v in self.variant_to_sum:
                    self._err(
                        "E_TYPE",
                        f"Variant '{v}' already belongs to sum type '{self.variant_to_sum[v]}'.",
                        node,
                    )
                else:
                    self.variant_to_sum[v] = alias_name
            self.sum_types[alias_name] = variants

        # Pass 2: validate dataclass fields and record their types/order
        for cls in class_nodes:
            field_types: dict[str, str] = {}
            field_order: list[str] = []
            for item in cls.body:
                if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                    self._check_type_annotation(item.annotation)
                    fname = item.target.id
                    field_types[fname] = _type_head(item.annotation) or "unknown"
                    field_order.append(fname)
                elif (
                    isinstance(item, ast.Expr)
                    and isinstance(item.value, ast.Constant)
                    and isinstance(item.value.value, str)
                ):
                    continue
                elif isinstance(item, ast.Pass):
                    continue
                else:
                    self._err(
                        "E_SOUNDNESS",
                        f"Frozen dataclass '{cls.name}' may only contain typed field declarations.",
                        item,
                    )
            self.dataclass_fields[cls.name] = field_types
            self.dataclass_field_order[cls.name] = field_order

    def _check_imports_and_globals(self) -> None:
        seen_globals: set[str] = set()
        for stmt in self.tree.body:
            if isinstance(stmt, ast.ImportFrom):
                for alias in stmt.names:
                    if alias.name in {"Any", "cast"}:
                        self._err(
                            "E_SOUNDNESS",
                            f"Importing '{alias.name}' is banned in pyspec.",
                            stmt,
                        )
            elif isinstance(stmt, ast.Import):
                continue
            elif isinstance(stmt, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and _is_type_alias_ann(stmt.annotation)
            ):
                continue
            elif (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                continue
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                self._check_type_annotation(stmt.annotation)
                if _is_mutable_type(stmt.annotation):
                    self._err(
                        "E_SOUNDNESS",
                        f"Mutable global '{stmt.target.id}' is banned in pyspec.",
                        stmt,
                    )
                if stmt.target.id in seen_globals:
                    self._err(
                        "E_SOUNDNESS",
                        f"Reassigning global '{stmt.target.id}' is banned in pyspec.",
                        stmt,
                    )
                seen_globals.add(stmt.target.id)
                t = _type_head(stmt.annotation)
                if t is not None:
                    self.const_types[stmt.target.id] = t
                if stmt.value is not None:
                    if isinstance(stmt.value, (ast.List, ast.Dict, ast.Set)):
                        self._err(
                            "E_SOUNDNESS",
                            f"Mutable global '{stmt.target.id}' is banned in pyspec.",
                            stmt,
                        )
                    self._check_expr_soundness(stmt.value, {}, in_contract=False)
            elif isinstance(stmt, ast.Assign):
                if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                    self._err("E_SOUNDNESS", "Complex global assignments are banned.", stmt)
                    continue
                gname = stmt.targets[0].id
                if isinstance(stmt.value, (ast.List, ast.Dict, ast.Set)):
                    self._err(
                        "E_SOUNDNESS",
                        f"Mutable global '{gname}' is banned in pyspec.",
                        stmt,
                    )
                if gname in seen_globals:
                    self._err(
                        "E_SOUNDNESS",
                        f"Reassigning global '{gname}' is banned in pyspec.",
                        stmt,
                    )
                seen_globals.add(gname)
                inferred = self._infer_expr_type(stmt.value, self.const_types)
                if inferred in MUTABLE_CONTAINER_BASES:
                    self._err(
                        "E_SOUNDNESS",
                        f"Mutable global '{gname}' is banned in pyspec.",
                        stmt,
                    )
                self.const_types[gname] = inferred
                self._check_expr_soundness(stmt.value, self.const_types, in_contract=False)
            else:
                self._err(
                    "E_SOUNDNESS",
                    f"Top-level statement '{type(stmt).__name__}' is not allowed in pyspec.",
                    stmt,
                )

    def _check_type_annotation(self, ann: ast.expr | None) -> None:
        if ann is None:
            return
        if isinstance(ann, ast.Name):
            if ann.id in BANNED_TYPES:
                self._err("E_TYPE", f"Type '{ann.id}' is banned in pyspec.", ann)
            elif (
                ann.id in ALLOWED_BASE_TYPES
                or ann.id in self.dataclasses
                or ann.id in self.sum_types
            ):
                return
            elif ann.id in ALLOWED_GENERIC_BASES:
                self._err(
                    "E_TYPE",
                    f"Generic type '{ann.id}' requires explicit type parameter(s).",
                    ann,
                )
            else:
                self._err("E_TYPE", f"Unsupported type annotation '{ann.id}'.", ann)
        elif isinstance(ann, ast.Constant) and ann.value is None:
            return
        elif isinstance(ann, ast.Subscript):
            base = _type_head(ann.value)
            if base in BANNED_TYPES:
                self._err("E_TYPE", f"Type '{base}' is banned in pyspec.", ann)
                return
            if base not in ALLOWED_GENERIC_BASES:
                self._err("E_TYPE", f"Unsupported generic type '{base}'.", ann)
                return
            if isinstance(ann.slice, ast.Tuple):
                for elt in ann.slice.elts:
                    if isinstance(elt, ast.Constant) and elt.value is Ellipsis:
                        continue
                    self._check_type_annotation(elt)
            else:
                self._check_type_annotation(ann.slice)
        elif isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
            # Allow `T | None` (Optional shorthand)
            left_none = isinstance(ann.left, ast.Constant) and ann.left.value is None
            right_none = isinstance(ann.right, ast.Constant) and ann.right.value is None
            if not (left_none or right_none):
                self._err(
                    "E_TYPE",
                    "Only `T | None` union annotations are allowed in pyspec.",
                    ann,
                )
            self._check_type_annotation(ann.left)
            self._check_type_annotation(ann.right)
        elif isinstance(ann, ast.Attribute):
            if ann.attr in BANNED_TYPES:
                self._err("E_TYPE", f"Type '{ann.attr}' is banned in pyspec.", ann)
        else:
            self._err(
                "E_TYPE",
                f"Unsupported type annotation syntax '{type(ann).__name__}'.",
                ann,
            )

    def _check_function(self, fn: ast.FunctionDef) -> None:
        if fn.args.vararg or fn.args.kwarg:
            self._err("E_SOUNDNESS", "*args and **kwargs are banned in pyspec.", fn)
        if fn.args.kwonlyargs:
            self._err("E_SOUNDNESS", "Keyword-only parameters are not supported in pyspec.", fn)

        var_types: dict[str, str] = dict(self.const_types)
        mut_alive: dict[str, bool] = {}

        for arg in fn.args.args:
            if arg.annotation is None:
                self._err("E_TYPE", f"Parameter '{arg.arg}' requires a type annotation.", arg)
            else:
                self._check_type_annotation(arg.annotation)
                t = _type_head(arg.annotation) or "unknown"
                var_types[arg.arg] = t
                if _is_mutable_type(arg.annotation):
                    mut_alive[arg.arg] = True

        if fn.returns is None:
            self._err("E_TYPE", f"Function '{fn.name}' requires a return type annotation.", fn)
        else:
            self._check_type_annotation(fn.returns)

        dec_names = [_decorator_name(d) for d in fn.decorator_list]
        for dec in fn.decorator_list:
            dname = _decorator_name(dec)
            if dname not in PYSPEC_DECORATORS:
                self._err("E_SOUNDNESS", f"Unsupported decorator '@{dname}'.", dec)
            elif dname in {"requires", "ensures"} and isinstance(dec, ast.Call):
                for a in dec.args:
                    self._check_contract_expr(a, fn, var_types)

        if "inductive" in dec_names:
            self._check_inductive_def(fn)
            return

        if "lean_spec" in dec_names or _is_ellipsis_body(fn.body):
            return

        ret_type = _type_head(fn.returns) or "unknown"
        self._check_block(fn.body, var_types, mut_alive, ret_type, in_loop=False)

    def _check_contract_expr(
        self, expr: ast.expr, fn: ast.FunctionDef, param_types: dict[str, str]
    ) -> None:
        if isinstance(expr, ast.Lambda):
            env = dict(param_types)
            # Bind lambda parameter names to corresponding function parameter types + return type
            fn_param_types = [param_types.get(a.arg, "unknown") for a in fn.args.args]
            ret_type = _type_head(fn.returns) or "unknown"
            for idx, larg in enumerate(expr.args.args):
                if idx < len(fn_param_types):
                    env[larg.arg] = fn_param_types[idx]
                else:
                    env[larg.arg] = ret_type
            self._check_expr_soundness(expr.body, env, in_contract=True)
        else:
            self._check_expr_soundness(expr, param_types, in_contract=True)

    def _check_inductive_def(self, fn: ast.FunctionDef) -> None:
        if _type_head(fn.returns) != "Prop":
            self._err(
                "E_POSITIVITY",
                f"@inductive predicate '{fn.name}' must have return type `Prop`.",
                fn,
            )
        rules_found = 0
        for stmt in fn.body:
            if (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                continue
            if isinstance(stmt, ast.FunctionDef) and "rule" in [
                _decorator_name(d) for d in stmt.decorator_list
            ]:
                rules_found += 1
                self._check_inductive_rule(fn.name, stmt)
            else:
                self._err(
                    "E_POSITIVITY",
                    f"@inductive '{fn.name}' body may only contain @rule definitions.",
                    stmt,
                )
        if rules_found == 0:
            self._err(
                "E_POSITIVITY",
                f"@inductive predicate '{fn.name}' must declare at least one @rule.",
                fn,
            )

    def _check_inductive_rule(self, pred_name: str, rule_fn: ast.FunctionDef) -> None:
        stmts = [
            s
            for s in rule_fn.body
            if not (
                isinstance(s, ast.Expr)
                and isinstance(s.value, ast.Constant)
                and isinstance(s.value.value, str)
            )
        ]
        if len(stmts) != 1 or not isinstance(stmts[0], ast.Return) or stmts[0].value is None:
            self._err(
                "E_POSITIVITY",
                f"@rule '{rule_fn.name}' must consist of a single `return <Horn clause>` statement.",
                rule_fn,
            )
            return
        self._check_horn_clause(pred_name, stmts[0].value)

    def _check_horn_clause(self, pred_name: str, expr: ast.expr) -> None:
        """Verify `expr` is `implies(p1, ... implies(pk, pred_name(...)))` with strictly positive premises."""
        if (
            isinstance(expr, ast.Call)
            and isinstance(expr.func, ast.Name)
            and expr.func.id == "implies"
            and len(expr.args) == 2
        ):
            self._check_strictly_positive(pred_name, expr.args[0], positive=True)
            self._check_horn_clause(pred_name, expr.args[1])
            return
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == pred_name:
            for arg in expr.args:
                self._forbid_occurrence(pred_name, arg)
            return
        self._err(
            "E_POSITIVITY",
            f"Inductive rule conclusion must be a direct application of '{pred_name}(...)'.",
            expr,
        )

    def _forbid_occurrence(self, pred_name: str, expr: ast.expr) -> None:
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Name) and sub.id == pred_name:
                self._err(
                    "E_POSITIVITY",
                    f"Non-strictly-positive occurrence of '{pred_name}' inside argument expression.",
                    sub,
                )

    def _check_strictly_positive(self, pred_name: str, expr: ast.expr, *, positive: bool) -> None:
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
            fname = expr.func.id
            if fname == pred_name:
                if not positive:
                    self._err(
                        "E_POSITIVITY",
                        f"Negative (non-strictly-positive) recursive occurrence of '{pred_name}'.",
                        expr,
                    )
                for arg in expr.args:
                    self._forbid_occurrence(pred_name, arg)
                return
            if fname == "implies" and len(expr.args) == 2:
                # Inside a premise, `A -> B` puts `A` in negative position!
                self._check_strictly_positive(pred_name, expr.args[0], positive=not positive)
                self._check_strictly_positive(pred_name, expr.args[1], positive=positive)
                return
            if fname == "iff" and len(expr.args) == 2:
                # `iff` uses both polarities, so recursive occurrences are forbidden in both sides.
                self._forbid_occurrence(pred_name, expr.args[0])
                self._forbid_occurrence(pred_name, expr.args[1])
                return
            if fname in {"forall", "exists"} and expr.args and isinstance(expr.args[-1], ast.Lambda):
                self._check_strictly_positive(pred_name, expr.args[-1].body, positive=positive)
                return
            for arg in expr.args:
                self._forbid_occurrence(pred_name, arg)
            return
        if isinstance(expr, ast.BoolOp):
            for v in expr.values:
                self._check_strictly_positive(pred_name, v, positive=positive)
            return
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, (ast.BitAnd, ast.BitOr)):
            self._check_strictly_positive(pred_name, expr.left, positive=positive)
            self._check_strictly_positive(pred_name, expr.right, positive=positive)
            return
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.Not, ast.Invert)):
            self._check_strictly_positive(pred_name, expr.operand, positive=not positive)
            return
        self._forbid_occurrence(pred_name, expr)

    def _check_block(
        self,
        stmts: list[ast.stmt],
        var_types: dict[str, str],
        mut_alive: dict[str, bool],
        ret_type: str,
        *,
        in_loop: bool,
    ) -> None:
        for stmt in stmts:
            self._check_stmt(stmt, var_types, mut_alive, ret_type, in_loop=in_loop)

    def _check_stmt(
        self,
        stmt: ast.stmt,
        var_types: dict[str, str],
        mut_alive: dict[str, bool],
        ret_type: str,
        *,
        in_loop: bool,
    ) -> None:
        if isinstance(stmt, ast.Pass):
            return
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ):
            return
        if isinstance(stmt, (ast.Global, ast.Nonlocal)):
            self._err("E_SOUNDNESS", "global/nonlocal statements are banned in pyspec.", stmt)
            return
        if isinstance(stmt, (ast.Try, ast.With, ast.Delete, ast.ClassDef, ast.FunctionDef)):
            self._err(
                "E_CONTROL_FLOW",
                f"Statement '{type(stmt).__name__}' is not allowed inside pyspec functions.",
                stmt,
            )
            return
        if isinstance(stmt, ast.Expr):
            self._check_expr_with_ownership(stmt.value, var_types, mut_alive, in_contract=False)
            return
        if isinstance(stmt, ast.Return):
            if stmt.value is not None:
                self._check_expr_with_ownership(stmt.value, var_types, mut_alive, in_contract=False)
                expr_t = self._infer_expr_type(stmt.value, var_types)
                if (ret_type == "int" and expr_t == "bool") or (
                    ret_type == "bool" and expr_t == "int"
                ):
                    self._err(
                        "E_BOOL_INT",
                        f"Cannot conflate `int` and `bool` on return (expected `{ret_type}`, got `{expr_t}`).",
                        stmt,
                    )
            return
        if isinstance(stmt, ast.Raise):
            if stmt.exc is not None:
                self._check_expr_with_ownership(stmt.exc, var_types, mut_alive, in_contract=False)
            return
        if isinstance(stmt, ast.AnnAssign):
            self._check_type_annotation(stmt.annotation)
            if not isinstance(stmt.target, ast.Name):
                self._err("E_SOUNDNESS", "Only variable targets are allowed in annotated assignments.", stmt)
                return
            t = _type_head(stmt.annotation) or "unknown"
            if stmt.value is not None:
                self._check_assignment_rhs(stmt.target.id, stmt.value, var_types, mut_alive, declared_type=t)
            var_types[stmt.target.id] = t
            if t in MUTABLE_CONTAINER_BASES:
                mut_alive[stmt.target.id] = True
            return
        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1:
                self._err("E_ALIAS", "Chained assignments (`a = b = ...`) are banned to prevent aliasing.", stmt)
                return
            target = stmt.targets[0]
            if isinstance(target, ast.Attribute):
                self._err("E_SOUNDNESS", "Attribute mutation / monkey-patching is banned in pyspec.", stmt)
                return
            if isinstance(target, ast.Subscript):
                # In-place container update `xs[i] = v`
                if isinstance(target.value, ast.Name) and target.value.id in mut_alive:
                    if not mut_alive[target.value.id]:
                        self._err(
                            "E_ALIAS",
                            f"Use of moved mutable container '{target.value.id}' in subscript assignment.",
                            target,
                        )
                self._check_expr_with_ownership(target.slice, var_types, mut_alive, in_contract=False)
                self._check_expr_with_ownership(stmt.value, var_types, mut_alive, in_contract=False)
                # Reject self-insertion `xs[i] = xs`
                if (
                    isinstance(target.value, ast.Name)
                    and isinstance(stmt.value, ast.Name)
                    and target.value.id == stmt.value.id
                    and stmt.value.id in mut_alive
                ):
                    self._err("E_ALIAS", f"Cannot store mutable container '{stmt.value.id}' inside itself.", stmt)
                return
            if isinstance(target, ast.Name):
                self._check_assignment_rhs(
                    target.id, stmt.value, var_types, mut_alive, declared_type=var_types.get(target.id)
                )
                return
            if isinstance(target, ast.Tuple):
                self._check_expr_with_ownership(stmt.value, var_types, mut_alive, in_contract=False)
                elem_types: list[str] = []
                if isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name):
                    elem_types = self.func_return_tuples.get(stmt.value.func.id, [])
                elif isinstance(stmt.value, ast.Tuple):
                    elem_types = [self._infer_expr_type(e, var_types) for e in stmt.value.elts]
                for idx, elt in enumerate(target.elts):
                    if not isinstance(elt, ast.Name):
                        self._err("E_SOUNDNESS", "Tuple unpacking target must be plain variable names.", elt)
                    else:
                        inferred_t = elem_types[idx] if idx < len(elem_types) else "unknown"
                        var_types[elt.id] = inferred_t
                        if inferred_t in MUTABLE_CONTAINER_BASES:
                            mut_alive[elt.id] = True
                return
            self._err("E_SOUNDNESS", f"Unsupported assignment target '{type(target).__name__}'.", target)
            return
        if isinstance(stmt, ast.AugAssign):
            if isinstance(stmt.target, ast.Attribute):
                self._err("E_SOUNDNESS", "Attribute mutation is banned in pyspec.", stmt)
                return
            if isinstance(stmt.target, ast.Name):
                lhs_t = var_types.get(stmt.target.id, "unknown")
                rhs_t = self._infer_expr_type(stmt.value, var_types)
                if lhs_t == "bool" or rhs_t == "bool":
                    self._err("E_BOOL_INT", "Arithmetic augmented assignment on `bool` is banned.", stmt)
            self._check_expr_with_ownership(stmt.value, var_types, mut_alive, in_contract=False)
            return
        if isinstance(stmt, ast.If):
            self._check_condition(stmt.test, var_types, mut_alive)
            then_types = dict(var_types)
            then_mut = dict(mut_alive)
            else_types = dict(var_types)
            else_mut = dict(mut_alive)
            self._check_block(stmt.body, then_types, then_mut, ret_type, in_loop=in_loop)
            self._check_block(stmt.orelse, else_types, else_mut, ret_type, in_loop=in_loop)
            # Conservative merge: a mutable container moved in either branch is moved after `if`
            for k in list(mut_alive.keys()):
                mut_alive[k] = then_mut.get(k, False) and else_mut.get(k, False)
            for k in set(then_types) & set(else_types):
                if k not in var_types and then_types[k] == else_types[k]:
                    var_types[k] = then_types[k]
                    if k in then_mut and k in else_mut:
                        mut_alive[k] = then_mut[k] and else_mut[k]
            return
        if isinstance(stmt, ast.While):
            self._check_condition(stmt.test, var_types, mut_alive)
            before_mut = dict(mut_alive)
            self._check_block(stmt.body, dict(var_types), mut_alive, ret_type, in_loop=True)
            for k, was_alive in before_mut.items():
                if was_alive and not mut_alive.get(k, False):
                    self._err(
                        "E_ALIAS",
                        f"Mutable container '{k}' is moved inside a loop body (would alias/use-after-move on next iteration).",
                        stmt,
                    )
            return
        if isinstance(stmt, ast.For):
            if stmt.orelse:
                self._err("E_CONTROL_FLOW", "`for ... else` is not supported in pyspec.", stmt)
            if not isinstance(stmt.target, ast.Name):
                self._err("E_CONTROL_FLOW", "`for` loop target must be a single variable name.", stmt.target)
                return
            self._check_expr_with_ownership(stmt.iter, var_types, mut_alive, in_contract=False)
            loop_types = dict(var_types)
            if isinstance(stmt.iter, ast.Call) and isinstance(stmt.iter.func, ast.Name) and stmt.iter.func.id == "range":
                loop_types[stmt.target.id] = "int"
            else:
                loop_types[stmt.target.id] = "unknown"
            before_mut = dict(mut_alive)
            self._check_block(stmt.body, loop_types, mut_alive, ret_type, in_loop=True)
            for k, was_alive in before_mut.items():
                if was_alive and not mut_alive.get(k, False):
                    self._err(
                        "E_ALIAS",
                        f"Mutable container '{k}' is moved inside a `for` loop body.",
                        stmt,
                    )
            return
        if isinstance(stmt, ast.Match):
            self._check_expr_with_ownership(stmt.subject, var_types, mut_alive, in_contract=False)
            subj_t = self._infer_expr_type(stmt.subject, var_types)
            arm_muts: list[dict[str, bool]] = []
            for case in stmt.cases:
                case_types = dict(var_types)
                case_mut = dict(mut_alive)
                self._check_match_pattern(case.pattern, subj_t, case_types, case_mut)
                if case.guard is not None:
                    self._check_condition(case.guard, case_types, case_mut)
                self._check_block(case.body, case_types, case_mut, ret_type, in_loop=in_loop)
                arm_muts.append(case_mut)
            if arm_muts:
                for k in list(mut_alive.keys()):
                    mut_alive[k] = all(m.get(k, False) for m in arm_muts)
            return
        if isinstance(stmt, (ast.Break, ast.Continue)):
            if not in_loop:
                self._err("E_CONTROL_FLOW", "break/continue outside of a loop.", stmt)
            return
        self._err(
            "E_CONTROL_FLOW",
            f"Unsupported statement '{type(stmt).__name__}' in pyspec.",
            stmt,
        )

    def _check_match_pattern(
        self,
        pat: ast.pattern,
        expected_type: str,
        var_types: dict[str, str],
        mut_alive: dict[str, bool],
    ) -> None:
        if isinstance(pat, ast.MatchAs):
            if pat.pattern is not None:
                self._check_match_pattern(pat.pattern, expected_type, var_types, mut_alive)
            if pat.name is not None:
                var_types[pat.name] = expected_type
                if expected_type in MUTABLE_CONTAINER_BASES:
                    mut_alive[pat.name] = True
            return
        if isinstance(pat, ast.MatchValue):
            self._check_expr_soundness(pat.value, var_types, in_contract=False)
            return
        if isinstance(pat, ast.MatchSingleton):
            return
        if isinstance(pat, ast.MatchOr):
            for sub in pat.patterns:
                self._check_match_pattern(sub, expected_type, var_types, mut_alive)
            return
        if isinstance(pat, ast.MatchClass):
            if not isinstance(pat.cls, ast.Name) or pat.cls.id not in self.dataclasses:
                self._err(
                    "E_TYPE",
                    "Match class pattern must target a @dataclass(frozen=True) declared in the module.",
                    pat,
                )
                return
            cls_name = pat.cls.id
            f_order = self.dataclass_field_order.get(cls_name, [])
            f_types = self.dataclass_fields.get(cls_name, {})
            if len(pat.patterns) > len(f_order):
                self._err(
                    "E_TYPE",
                    f"Too many positional patterns for '{cls_name}' (expected at most {len(f_order)}).",
                    pat,
                )
            for idx, sub in enumerate(pat.patterns):
                ft = f_types.get(f_order[idx], "unknown") if idx < len(f_order) else "unknown"
                self._check_match_pattern(sub, ft, var_types, mut_alive)
            for attr, sub in zip(pat.kwd_attrs, pat.kwd_patterns):
                if attr not in f_types:
                    self._err("E_TYPE", f"Unknown field '{attr}' on dataclass '{cls_name}'.", pat)
                    continue
                self._check_match_pattern(sub, f_types[attr], var_types, mut_alive)
            return
        self._err(
            "E_CONTROL_FLOW",
            f"Unsupported match pattern '{type(pat).__name__}' in pyspec.",
            pat,
        )

    def _check_assignment_rhs(
        self,
        lhs: str,
        rhs: ast.expr,
        var_types: dict[str, str],
        mut_alive: dict[str, bool],
        *,
        declared_type: str | None,
    ) -> None:
        rhs_t = self._infer_expr_type(rhs, var_types)
        if declared_type in {"int", "bool"} and rhs_t in {"int", "bool"} and declared_type != rhs_t:
            self._err(
                "E_BOOL_INT",
                f"Cannot assign `{rhs_t}` value to `{declared_type}` variable '{lhs}'.",
                rhs,
            )

        # Direct move: `b = a` where `a` is a mutable container variable
        if isinstance(rhs, ast.Name) and rhs.id in mut_alive:
            if not mut_alive[rhs.id]:
                self._err(
                    "E_ALIAS",
                    f"Use of moved mutable container '{rhs.id}' in assignment to '{lhs}'.",
                    rhs,
                )
            elif rhs.id != lhs:
                # Ownership moves from `rhs.id` to `lhs`
                mut_alive[rhs.id] = False
                mut_alive[lhs] = True
                var_types[lhs] = var_types.get(rhs.id, rhs_t)
            return

        # Copying produces a fresh owner without moving the source
        if _is_copy_expr(rhs):
            self._check_expr_with_ownership(rhs, var_types, mut_alive, in_contract=False)
            var_types[lhs] = declared_type or rhs_t
            if var_types[lhs] in MUTABLE_CONTAINER_BASES:
                mut_alive[lhs] = True
            return

        self._check_expr_with_ownership(rhs, var_types, mut_alive, in_contract=False)
        inferred = declared_type or rhs_t
        var_types[lhs] = inferred
        if inferred in MUTABLE_CONTAINER_BASES:
            mut_alive[lhs] = True

    def _check_condition(
        self, test: ast.expr, var_types: dict[str, str], mut_alive: dict[str, bool]
    ) -> None:
        self._check_expr_with_ownership(test, var_types, mut_alive, in_contract=False)
        test_t = self._infer_expr_type(test, var_types)
        if test_t == "int":
            self._err(
                "E_BOOL_INT",
                "Cannot use an `int` directly as a boolean condition; compare explicitly (e.g. `x != 0`).",
                test,
            )

    def _check_expr_with_ownership(
        self,
        expr: ast.expr,
        var_types: dict[str, str],
        mut_alive: dict[str, bool],
        *,
        in_contract: bool,
    ) -> None:
        self._check_expr_soundness(expr, var_types, in_contract=in_contract)
        if in_contract:
            return

        # Check use-after-move for any read of a mutable variable
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Name) and sub.id in mut_alive and not mut_alive[sub.id]:
                self._err(
                    "E_ALIAS",
                    f"Use of moved mutable container '{sub.id}'. Use `.copy()` if you need an independent copy.",
                    sub,
                )

        # Check calls for duplicate mutable arguments: `f(a, a)` or `a.extend(a)`
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Call):
                cname = _decorator_name(sub.func)
                if cname in PURE_PREDICATE_CALLS:
                    continue
                seen_mut: set[str] = set()
                # Include receiver for method calls (e.g. `a.extend(a)`)
                if isinstance(sub.func, ast.Attribute) and isinstance(sub.func.value, ast.Name):
                    recv = sub.func.value.id
                    if recv in mut_alive and sub.func.attr != "copy":
                        seen_mut.add(recv)
                for arg in sub.args:
                    if isinstance(arg, ast.Name) and arg.id in mut_alive:
                        if arg.id in seen_mut:
                            self._err(
                                "E_ALIAS",
                                f"Aliased mutable container '{arg.id}' passed multiple times to call.",
                                arg,
                            )
                        seen_mut.add(arg.id)
                for kw in sub.keywords:
                    if isinstance(kw.value, ast.Name) and kw.value.id in mut_alive:
                        if kw.value.id in seen_mut:
                            self._err(
                                "E_ALIAS",
                                f"Aliased mutable container '{kw.value.id}' passed multiple times to call.",
                                kw.value,
                            )
                        seen_mut.add(kw.value.id)
                # Constructing a frozen dataclass with a mutable container moves ownership into it
                if isinstance(sub.func, ast.Name) and sub.func.id in self.dataclasses:
                    for arg in list(sub.args) + [kw.value for kw in sub.keywords]:
                        if isinstance(arg, ast.Name) and arg.id in mut_alive:
                            mut_alive[arg.id] = False
            elif isinstance(sub, (ast.List, ast.Tuple)):
                # Embedding a mutable container inside another container moves it unless `.copy()`
                for elt in sub.elts:
                    if isinstance(elt, ast.Name) and elt.id in mut_alive:
                        if not mut_alive[elt.id]:
                            self._err(
                                "E_ALIAS",
                                f"Use of moved mutable container '{elt.id}' inside container literal.",
                                elt,
                            )
                        else:
                            mut_alive[elt.id] = False
            elif isinstance(sub, ast.Dict):
                for val in sub.values:
                    if isinstance(val, ast.Name) and val.id in mut_alive:
                        if not mut_alive[val.id]:
                            self._err(
                                "E_ALIAS",
                                f"Use of moved mutable container '{val.id}' inside dict literal.",
                                val,
                            )
                        else:
                            mut_alive[val.id] = False

    def _check_expr_soundness(
        self, expr: ast.expr, var_types: dict[str, str], *, in_contract: bool
    ) -> None:
        if isinstance(expr, ast.Constant):
            if isinstance(expr.value, float):
                self._err("E_TYPE", "Floating-point literals are not supported in pyspec.", expr)
            return
        if isinstance(expr, ast.Name):
            if expr.id in BANNED_CALLS:
                self._err("E_SOUNDNESS", f"Reference to banned builtin '{expr.id}'.", expr)
            return
        if isinstance(expr, ast.Lambda):
            if not in_contract:
                self._err(
                    "E_SOUNDNESS",
                    "Lambdas are only allowed inside specification contracts and higher-order predicates.",
                    expr,
                )
                return
            self._check_expr_soundness(expr.body, var_types, in_contract=True)
            return
        if isinstance(expr, ast.Starred):
            self._err("E_SOUNDNESS", "Starred unpacking is not supported in pyspec.", expr)
            return
        if isinstance(expr, ast.NamedExpr):
            self._err("E_SOUNDNESS", "Walrus operator (`:=`) is not supported in pyspec.", expr)
            return
        if isinstance(expr, ast.Call):
            for kw in expr.keywords:
                if kw.arg is None:
                    self._err("E_SOUNDNESS", "`**, kwargs` unpacking is banned in pyspec.", expr)
            cname = _decorator_name(expr.func)
            if cname in BANNED_CALLS:
                self._err("E_SOUNDNESS", f"Call to '{cname}(...)' is banned in pyspec.", expr)
            # Allow lambdas as predicate arguments to higher-order `pyspec` helpers
            ho_pred = cname in {"forall", "exists", "count_p", "exists_in_range", "forall_in_range"}
            for arg in expr.args:
                self._check_expr_soundness(arg, var_types, in_contract=in_contract or ho_pred)
            for kw in expr.keywords:
                self._check_expr_soundness(kw.value, var_types, in_contract=in_contract)
            return
        if isinstance(expr, ast.BinOp):
            self._check_expr_soundness(expr.left, var_types, in_contract=in_contract)
            self._check_expr_soundness(expr.right, var_types, in_contract=in_contract)
            lt = self._infer_expr_type(expr.left, var_types)
            rt = self._infer_expr_type(expr.right, var_types)
            if isinstance(expr.op, ast.Div):
                self._err(
                    "E_TYPE",
                    "True division `/` (float) is banned in pyspec; use floored integer division `//`.",
                    expr,
                )
            elif isinstance(expr.op, (ast.BitAnd, ast.BitOr)) and (
                in_contract or lt == "Prop" or rt == "Prop"
            ):
                # Allow `&` / `|` on `PropLike` in contracts/inductive rules
                return
            elif lt == "bool" or rt == "bool":
                self._err(
                    "E_BOOL_INT",
                    "Arithmetic/bitwise operation on `bool` is banned (no int/bool conflation).",
                    expr,
                )
            return
        if isinstance(expr, ast.UnaryOp):
            self._check_expr_soundness(expr.operand, var_types, in_contract=in_contract)
            ot = self._infer_expr_type(expr.operand, var_types)
            if isinstance(expr.op, (ast.UAdd, ast.USub)) and ot == "bool":
                self._err("E_BOOL_INT", "Unary arithmetic on `bool` is banned.", expr)
            if isinstance(expr.op, ast.Not) and ot == "int":
                self._err("E_BOOL_INT", "Logical `not` on `int` is banned; compare explicitly.", expr)
            return
        if isinstance(expr, ast.BoolOp):
            for v in expr.values:
                self._check_expr_soundness(v, var_types, in_contract=in_contract)
                vt = self._infer_expr_type(v, var_types)
                if vt == "int":
                    self._err("E_BOOL_INT", "Boolean operator on `int` is banned.", v)
            return
        if isinstance(expr, ast.Compare):
            self._check_expr_soundness(expr.left, var_types, in_contract=in_contract)
            prev_t = self._infer_expr_type(expr.left, var_types)
            for op, comp in zip(expr.ops, expr.comparators):
                self._check_expr_soundness(comp, var_types, in_contract=in_contract)
                cur_t = self._infer_expr_type(comp, var_types)
                if isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
                    if prev_t == "bool" or cur_t == "bool":
                        self._err("E_BOOL_INT", "Ordering comparison on `bool` is banned.", expr)
                elif isinstance(op, (ast.Eq, ast.NotEq)):
                    if {prev_t, cur_t} == {"int", "bool"}:
                        self._err(
                            "E_BOOL_INT",
                            "Comparing `int` and `bool` for equality is banned (no int/bool conflation).",
                            expr,
                        )
                prev_t = cur_t
            return
        if isinstance(expr, ast.IfExp):
            self._check_expr_soundness(expr.test, var_types, in_contract=in_contract)
            if self._infer_expr_type(expr.test, var_types) == "int":
                self._err("E_BOOL_INT", "Ternary condition must be `bool`, not `int`.", expr.test)
            self._check_expr_soundness(expr.body, var_types, in_contract=in_contract)
            self._check_expr_soundness(expr.orelse, var_types, in_contract=in_contract)
            return
        if isinstance(expr, ast.Subscript):
            self._check_expr_soundness(expr.value, var_types, in_contract=in_contract)
            if isinstance(expr.slice, ast.Slice):
                for part in (expr.slice.lower, expr.slice.upper, expr.slice.step):
                    if part is not None:
                        self._check_expr_soundness(part, var_types, in_contract=in_contract)
                if expr.slice.step is not None:
                    self._err("E_SYNTAX", "Slice steps (`xs[a:b:step]`) are not supported in pyspec.", expr)
            else:
                self._check_expr_soundness(expr.slice, var_types, in_contract=in_contract)
                if self._infer_expr_type(expr.slice, var_types) == "bool":
                    self._err("E_BOOL_INT", "Indexing with `bool` is banned.", expr.slice)
            return
        if isinstance(expr, ast.GeneratorExp):
            # Allowed for bounded `all(...)` / `any(...)`
            env = dict(var_types)
            for gen in expr.generators:
                self._check_expr_soundness(gen.iter, env, in_contract=in_contract)
                if isinstance(gen.target, ast.Name):
                    env[gen.target.id] = "int" if (
                        isinstance(gen.iter, ast.Call)
                        and isinstance(gen.iter.func, ast.Name)
                        and gen.iter.func.id == "range"
                    ) else "unknown"
                for cond in gen.ifs:
                    self._check_expr_soundness(cond, env, in_contract=in_contract)
            self._check_expr_soundness(expr.elt, env, in_contract=in_contract)
            return
        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                self._check_expr_soundness(child, var_types, in_contract=in_contract)

    def _infer_expr_type(self, expr: ast.expr, var_types: dict[str, str]) -> str:
        if isinstance(expr, ast.Constant):
            if isinstance(expr.value, bool):
                return "bool"
            if isinstance(expr.value, int):
                return "int"
            if isinstance(expr.value, str):
                return "str"
            if expr.value is None:
                return "None"
            return "unknown"
        if isinstance(expr, ast.Name):
            return var_types.get(expr.id, "unknown")
        if isinstance(expr, ast.Attribute):
            base_t = self._infer_expr_type(expr.value, var_types)
            if base_t in self.dataclass_fields:
                return self.dataclass_fields[base_t].get(expr.attr, "unknown")
            return "unknown"
        if isinstance(expr, ast.List):
            return "list"
        if isinstance(expr, ast.Dict):
            return "dict"
        if isinstance(expr, ast.Tuple):
            return "tuple"
        if isinstance(expr, (ast.Compare, ast.BoolOp)):
            return "bool"
        if isinstance(expr, ast.UnaryOp):
            if isinstance(expr.op, ast.Not):
                return "bool"
            if isinstance(expr.op, ast.Invert):
                return self._infer_expr_type(expr.operand, var_types)
            return "int"
        if isinstance(expr, ast.BinOp):
            lt = self._infer_expr_type(expr.left, var_types)
            rt = self._infer_expr_type(expr.right, var_types)
            if lt == "Prop" or rt == "Prop":
                return "Prop"
            if lt == "str" and isinstance(expr.op, ast.Add):
                return "str"
            if lt == "list" and isinstance(expr.op, ast.Add):
                return "list"
            return "int"
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute):
                if expr.func.attr == "copy":
                    return self._infer_expr_type(expr.func.value, var_types)
                return "unknown"
            if isinstance(expr.func, ast.Name):
                fname = expr.func.id
                if fname in {"len", "abs", "sum_range", "count_p"}:
                    return "int"
                if fname == "str":
                    return "str"
                if fname in {
                    "sorted_list",
                    "sorted_range",
                    "strictly_sorted",
                    "strictly_sorted_range",
                    "partitioned",
                    "perm",
                    "bag_eq",
                    "all_unique",
                    "same_elems",
                    "same_size",
                    "eq_outside",
                    "exists_in_range",
                    "forall_in_range",
                    "all",
                    "any",
                }:
                    return "bool"
                if fname in {"forall", "exists"}:
                    return "Prop"
                if fname == "list":
                    return "list"
                if fname == "dict":
                    return "dict"
                if fname in self.func_returns:
                    return self.func_returns[fname]
                if fname in self.dataclasses:
                    return fname
        if isinstance(expr, ast.Subscript) and isinstance(expr.slice, ast.Slice):
            return self._infer_expr_type(expr.value, var_types)
        return "unknown"

    def _infer_effects(self) -> dict[str, FunctionEffects]:
        direct_fallible: dict[str, bool] = {}
        direct_pycompat: dict[str, bool] = {}
        callees: dict[str, set[str]] = {}
        meta_flags: dict[str, tuple[bool, bool, bool, str | None]] = {}

        for name, fn in self.func_defs.items():
            dec_names = {_decorator_name(d) for d in fn.decorator_list}
            is_ghost = "spec" in dec_names
            is_inductive = "inductive" in dec_names
            lean_target = _find_lean_target(fn)
            is_contract_only = (
                is_inductive or lean_target is not None or _is_ellipsis_body(fn.body)
            )
            meta_flags[name] = (is_contract_only, is_ghost, is_inductive, lean_target)

            fallible = False
            pycompat = False
            called: set[str] = set()

            if not is_contract_only and not (is_ghost and _type_head(fn.returns) in {"Prop", "PropLike"}):
                for node in _iter_value_nodes(fn.body):
                    if isinstance(node, ast.Raise):
                        fallible = True
                        pycompat = True
                    elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.FloorDiv, ast.Mod)):
                        fallible = True
                        pycompat = True
                    elif isinstance(node, ast.Subscript):
                        if isinstance(node.slice, ast.Slice):
                            pycompat = True
                        else:
                            fallible = True
                            pycompat = True
                    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                        if node.func.id in self.func_defs:
                            called.add(node.func.id)
            direct_fallible[name] = fallible
            direct_pycompat[name] = pycompat
            callees[name] = called

        # Propagate fallibility / PyCompat usage across intra-module calls (fixed point).
        changed = True
        while changed:
            changed = False
            for name, cs in callees.items():
                for c in cs:
                    if direct_fallible.get(c, False) and not direct_fallible[name]:
                        direct_fallible[name] = True
                        direct_pycompat[name] = True
                        changed = True
                    if direct_pycompat.get(c, False) and not direct_pycompat[name]:
                        direct_pycompat[name] = True
                        changed = True

        result: dict[str, FunctionEffects] = {}
        for name in self.func_defs:
            is_contract_only, is_ghost, is_inductive, lean_target = meta_flags[name]
            result[name] = FunctionEffects(
                name=name,
                is_fallible=direct_fallible[name],
                uses_pycompat=direct_pycompat[name],
                is_contract_only=is_contract_only,
                is_ghost=is_ghost,
                is_inductive=is_inductive,
                lean_target=lean_target,
            )
        return result


def _iter_value_nodes(stmts: list[ast.stmt]) -> list[ast.AST]:
    """Collect AST nodes inside statements while skipping type annotations (`AnnAssign.annotation`)."""
    nodes: list[ast.AST] = []

    def visit(node: ast.AST) -> None:
        nodes.append(node)
        if isinstance(node, ast.AnnAssign):
            visit(node.target)
            if node.value is not None:
                visit(node.value)
            return
        for child in ast.iter_child_nodes(node):
            visit(child)

    for s in stmts:
        visit(s)
    return nodes


def _contract_only_def_lines(source: str) -> set[int]:
    """Return line numbers of contract-only (`...`), `@inductive`, and `@lean_spec` defs."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return set()
    lines: set[int] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            decs = {_decorator_name(d) for d in stmt.decorator_list}
            if "inductive" in decs or "lean_spec" in decs or _is_ellipsis_body(stmt.body):
                lines.add(stmt.lineno)
    return lines


def check_ast(source: str) -> tuple[list[CheckError], dict[str, FunctionEffects]]:
    """Run Stage 2 AST checks and effect inference on Python source text."""
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return (
            [CheckError(code="E_SYNTAX", message=str(exc.msg), line=exc.lineno or 0)],
            {},
        )
    analyzer = _Stage2Analyzer(tree)
    return analyzer.run()


TY_STRICT_RULES: tuple[str, ...] = (
    "missing-type-argument",
    "unsound-assignment",
    "unsound-return",
    "possibly-unresolved-reference",
    "possibly-missing-attribute",
    "blanket-ignore-comment",
    "truthiness-test-of-none-union",
)

_TY_ALLOWED_STUB_RULES: frozenset[str] = frozenset(
    {
        "invalid-implicit-return-in-function-with-stub-body",
        "invalid-implicit-return",
    }
)

_TY_CONCISE_RE = re.compile(r"^.+?:(\d+):(\d+):\s+(error|warning)\[([^\]]+)\]\s*(.*)$")


def _find_ty_executable() -> list[str]:
    venv_ty = Path(sys.executable).parent / "ty"
    if venv_ty.exists():
        return [str(venv_ty)]
    found = shutil.which("ty")
    if found is not None:
        return [found]
    return [sys.executable, "-m", "ty"]


def _find_mypy_executable() -> list[str]:
    venv_mypy = Path(sys.executable).parent / "mypy"
    if venv_mypy.exists():
        return [str(venv_mypy)]
    return [sys.executable, "-m", "mypy"]


def run_stage1_typecheck(
    file_path: Path,
    *,
    type_checker: str = "ty",
    python_root: Path | None = None,
    allowed_empty_body_lines: set[int] | None = None,
) -> list[CheckError]:
    """Run Stage 1 (`ty` by default; `mypy` and `pyright` also supported) on `file_path`."""
    root = python_root or Path(__file__).resolve().parent.parent
    env = dict(os.environ)
    existing = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{root}:{existing}" if existing else str(root)
    existing_mypy = env.get("MYPYPATH", "")
    env["MYPYPATH"] = f"{root}:{existing_mypy}" if existing_mypy else str(root)

    if type_checker == "ty":
        cmd = [
            *_find_ty_executable(),
            "check",
            "--project",
            str(root),
            "--python",
            sys.executable,
            "--extra-search-path",
            str(root),
            "--output-format",
            "concise",
            "--color",
            "never",
            "--no-progress",
            "--error-on-warning",
            "-c",
            "analysis.respect-type-ignore-comments=false",
        ]
        for rule in TY_STRICT_RULES:
            cmd.extend(["--error", rule])
        cmd.append(str(file_path))
    elif type_checker == "mypy":
        cmd = [
            *_find_mypy_executable(),
            "--strict",
            "--no-error-summary",
            "--show-error-codes",
            "--follow-imports=silent",
            str(file_path),
        ]
    elif type_checker == "pyright":
        cmd = ["pyright", str(file_path)]
    else:
        return [CheckError(code="E_CONFIG", message=f"Unknown type checker '{type_checker}'.")]

    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
    if proc.returncode == 0:
        return []

    allow_empty = allowed_empty_body_lines or set()
    errors: list[CheckError] = []
    combined = proc.stdout + "\n" + proc.stderr
    matched_any_diag = False

    if type_checker == "ty":
        for raw_line in combined.splitlines():
            line_str = raw_line.strip()
            if not line_str:
                continue
            m = _TY_CONCISE_RE.match(line_str)
            if m is not None:
                matched_any_diag = True
                lineno = int(m.group(1))
                col = int(m.group(2))
                rule = m.group(4)
                if rule in _TY_ALLOWED_STUB_RULES and lineno in allow_empty:
                    continue
                errors.append(
                    CheckError(code="E_STAGE1_TYPE", message=line_str, line=lineno, col=col)
                )
        if not matched_any_diag and combined.strip():
            errors.append(CheckError(code="E_STAGE1_TYPE", message=combined.strip()))
        return errors

    for raw_line in combined.splitlines():
        line_str = raw_line.strip()
        if not line_str:
            continue
        if ": error:" in line_str or " - error:" in line_str:
            matched_any_diag = True
            parts = line_str.split(":", 3)
            lineno = int(parts[1]) if len(parts) >= 3 and parts[1].isdigit() else 0
            if ("[empty-body]" in line_str or "[return]" in line_str) and lineno in allow_empty:
                continue
            errors.append(CheckError(code="E_STAGE1_TYPE", message=line_str, line=lineno))
    if not matched_any_diag and combined.strip():
        errors.append(CheckError(code="E_STAGE1_TYPE", message=combined.strip()))
    return errors


def check_file(
    file_path: str | Path,
    *,
    run_stage1: bool = True,
    type_checker: str = "ty",
) -> CheckResult:
    """Run the full two-stage checker (Stage 1 + Stage 2) on a Python file."""
    path = Path(file_path)
    source = path.read_text(encoding="utf-8")
    stage1_errors = (
        run_stage1_typecheck(
            path,
            type_checker=type_checker,
            allowed_empty_body_lines=_contract_only_def_lines(source),
        )
        if run_stage1
        else []
    )
    stage2_errors, effects = check_ast(source)
    return CheckResult(
        stage1_errors=stage1_errors,
        stage2_errors=stage2_errors,
        effects=effects,
    )


def check_source(
    source: str,
    *,
    run_stage1: bool = True,
    type_checker: str = "ty",
) -> CheckResult:
    """Run the full two-stage checker on an in-memory Python source string."""
    stage2_errors, effects = check_ast(source)
    stage1_errors: list[CheckError] = []
    if run_stage1:
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".py", encoding="utf-8", delete=False
        ) as tmp:
            tmp.write(source)
            tmp_path = Path(tmp.name)
        try:
            stage1_errors = run_stage1_typecheck(
                tmp_path,
                type_checker=type_checker,
                allowed_empty_body_lines=_contract_only_def_lines(source),
            )
        finally:
            tmp_path.unlink(missing_ok=True)
    return CheckResult(
        stage1_errors=stage1_errors,
        stage2_errors=stage2_errors,
        effects=effects,
    )
