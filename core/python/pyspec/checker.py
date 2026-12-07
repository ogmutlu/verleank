"""Two-stage static checker for the pure, total, immutable `pyspec` Python subset.

Stage 1 wraps Astral's `ty` to resolve types, check overloads/generics, and enforce soundness
rules (`missing-type-argument`, `unsound-assignment`, `unsound-return`, `blanket-ignore-comment`,
etc.) with `analysis.respect-type-ignore-comments=false`.

Stage 2 is a small, conservative, auditable AST checker enforcing:
1. Allowed type subset (`int`, `bool`, `str`, `list[T]`, `tuple[...]`,
   `Optional[T]` / `T | None`, `@dataclass(frozen=True)`, frozen-dataclass `TypeAlias` sums,
   `Prop`, `PropLike`).
2. Soundness lockdown: bans `Any`, `cast`, `eval`/`exec`/`compile`/`__import__`,
   `setattr`/`getattr`/`delattr`, mutable globals, dynamic attribute writes,
   `global`/`nonlocal`, `*args`/`**kwargs`, and `int`/`bool` conflation.
3. Pure immutability (zero container mutation): bans all mutating container methods
   (`.append`, `.extend`, `.pop`, `.insert`, `.clear`, `.reverse`, `.sort`, `.update`, ...),
   subscript item assignment (`xs[i] = v`), and in-place container augmented assignment.
   Because containers cannot be mutated anywhere in `pyspec`, aliasing is harmless by
   construction—eliminating the need for ownership/borrowing/move analysis.
4. Totality (zero partial/throwing operations): bans `raise`, `try`/`except`, raw `//`,
   raw `%`, raw slicing `xs[a:b]`, and unguarded `xs[i]` indexing in executable code.
   Authors use total helpers (`safe_div`, `safe_mod`, `fdiv`, `fmod`, `get_opt`, `get_or`,
   `slice_list`), pure list comprehensions, fixed-arity constant tuple indexing, or
   statically guarded indexing (`if 0 <= i < len(xs):`, `if i < 0 or i >= len(xs): return ...`,
   `for i in range(len(xs)):`).
5. Strict positivity of `@inductive` predicate rules.
6. Python-only `@oracle` boundary: `@oracle` functions and private (`_`-prefixed) helpers
   reachable only from `@oracle` functions are exempt from Stage 2 and never transpiled to
   Lean; non-oracle code and contracts are forbidden from referencing them.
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

BANNED_TYPES: frozenset[str] = frozenset(
    {"Any", "object", "float", "set", "frozenset", "bytearray", "dict"}
)

ALLOWED_BASE_TYPES: frozenset[str] = frozenset({"int", "bool", "str", "None", "Prop", "PropLike"})

ALLOWED_GENERIC_BASES: frozenset[str] = frozenset(
    {"list", "tuple", "Optional", "Sequence", "Callable"}
)

CONTAINER_BASES: frozenset[str] = frozenset({"list"})

MUTATING_METHODS: frozenset[str] = frozenset(
    {
        "append",
        "extend",
        "pop",
        "clear",
        "insert",
        "remove",
        "reverse",
        "sort",
        "update",
        "setdefault",
        "popitem",
    }
)

PYSPEC_DECORATORS: frozenset[str] = frozenset(
    {"requires", "ensures", "spec", "inductive", "rule", "lean_spec", "strategy", "target", "oracle"}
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
    """Inferred authoring mode for a checked `pyspec` function."""

    name: str
    is_contract_only: bool
    is_ghost: bool
    is_inductive: bool
    calls_contract_only: bool = False
    is_oracle: bool = False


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


def _unwrap_optional_ann(ann: ast.expr | None) -> ast.expr | None:
    """Unwrap `Optional[T]`, `T | None`, or `None | T` to `T`."""
    if ann is None:
        return None
    if isinstance(ann, ast.Subscript) and _type_head(ann.value) == "Optional":
        return ann.slice
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        if isinstance(ann.right, ast.Constant) and ann.right.value is None:
            return ann.left
        if isinstance(ann.left, ast.Constant) and ann.left.value is None:
            return ann.right
    return ann


def _is_container_type(ann: ast.expr | None) -> bool:
    unwrapped = _unwrap_optional_ann(ann)
    head = _type_head(unwrapped)
    return head in CONTAINER_BASES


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


def _tuple_elem_anns(ann: ast.expr | None) -> list[ast.expr]:
    if (
        isinstance(ann, ast.Subscript)
        and isinstance(ann.value, ast.Name)
        and ann.value.id == "tuple"
        and isinstance(ann.slice, ast.Tuple)
    ):
        return list(ann.slice.elts)
    return []


def _subscript_elem_ann(ann: ast.expr | None, index: ast.expr | None = None) -> ast.expr | None:
    if not isinstance(ann, ast.Subscript):
        return None
    base = _type_head(ann.value)
    if base in {"list", "Sequence"}:
        return ann.slice
    if base == "tuple" and isinstance(ann.slice, ast.Tuple) and index is not None:
        if isinstance(index, ast.Constant) and type(index.value) is int:
            idx = index.value
            elts = ann.slice.elts
            if 0 <= idx < len(elts):
                return elts[idx]
    return None


def _block_always_exits(stmts: list[ast.stmt]) -> bool:
    for stmt in stmts:
        if isinstance(stmt, ast.Return):
            return True
        if isinstance(stmt, ast.If) and stmt.orelse:
            if _block_always_exits(stmt.body) and _block_always_exits(stmt.orelse):
                return True
        if isinstance(stmt, ast.Match) and stmt.cases:
            if all(_block_always_exits(c.body) for c in stmt.cases):
                return True
    return False


# ============================================================================
# Shared static index-bounds guard helpers (shared by checker and ast_lower)
# ============================================================================


def _is_zero_int(expr: ast.expr) -> bool:
    return isinstance(expr, ast.Constant) and type(expr.value) is int and expr.value == 0


def _len_arg(expr: ast.expr) -> ast.expr | None:
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "len"
        and len(expr.args) == 1
        and not expr.keywords
    ):
        return expr.args[0]
    return None


def _match_lt_zero(cmp: ast.expr) -> ast.expr | None:
    """Match `idx < 0` or `0 > idx` and return `idx`."""
    if not isinstance(cmp, ast.Compare) or len(cmp.ops) != 1 or len(cmp.comparators) != 1:
        return None
    op, left, right = cmp.ops[0], cmp.left, cmp.comparators[0]
    if isinstance(op, ast.Lt) and _is_zero_int(right):
        return left
    if isinstance(op, ast.Gt) and _is_zero_int(left):
        return right
    return None


def _match_ge_len(cmp: ast.expr) -> tuple[ast.expr, ast.expr] | None:
    """Match `idx >= len(arr)` or `len(arr) <= idx` and return `(arr, idx)`."""
    if not isinstance(cmp, ast.Compare) or len(cmp.ops) != 1 or len(cmp.comparators) != 1:
        return None
    op, left, right = cmp.ops[0], cmp.left, cmp.comparators[0]
    if isinstance(op, ast.GtE):
        arr = _len_arg(right)
        if arr is not None:
            return arr, left
    if isinstance(op, ast.LtE):
        arr = _len_arg(left)
        if arr is not None:
            return arr, right
    return None


def _match_ge_zero(cmp: ast.expr) -> ast.expr | None:
    """Match `0 <= idx` or `idx >= 0` and return `idx`."""
    if not isinstance(cmp, ast.Compare) or len(cmp.ops) != 1 or len(cmp.comparators) != 1:
        return None
    op, left, right = cmp.ops[0], cmp.left, cmp.comparators[0]
    if isinstance(op, ast.LtE) and _is_zero_int(left):
        return right
    if isinstance(op, ast.GtE) and _is_zero_int(right):
        return left
    return None


def _match_lt_len(cmp: ast.expr) -> tuple[ast.expr, ast.expr] | None:
    """Match `idx < len(arr)` or `len(arr) > idx` and return `(arr, idx)`."""
    if not isinstance(cmp, ast.Compare) or len(cmp.ops) != 1 or len(cmp.comparators) != 1:
        return None
    op, left, right = cmp.ops[0], cmp.left, cmp.comparators[0]
    if isinstance(op, ast.Lt):
        arr = _len_arg(right)
        if arr is not None:
            return arr, left
    if isinstance(op, ast.Gt):
        arr = _len_arg(left)
        if arr is not None:
            return arr, right
    return None


def extract_neg_array_guard(test: ast.expr) -> tuple[ast.expr, ast.expr] | None:
    """Match `i < 0 or i >= len(arr)` (and equivalent orderings); returns `(arr, i)`."""
    if isinstance(test, ast.BoolOp) and isinstance(test.op, ast.Or) and len(test.values) == 2:
        idx1 = _match_lt_zero(test.values[0])
        ge_pair = _match_ge_len(test.values[1])
        if idx1 is not None and ge_pair is not None:
            arr, idx2 = ge_pair
            if ast.dump(idx1) == ast.dump(idx2):
                return arr, idx1
        ge_pair2 = _match_ge_len(test.values[0])
        idx3 = _match_lt_zero(test.values[1])
        if ge_pair2 is not None and idx3 is not None:
            arr, idx2 = ge_pair2
            if ast.dump(idx2) == ast.dump(idx3):
                return arr, idx3
    return None


def extract_pos_array_guard(test: ast.expr) -> tuple[ast.expr, ast.expr] | None:
    """Match `0 <= i < len(arr)` or `0 <= i and i < len(arr)` (and equivalents); returns `(arr, i)`."""
    if (
        isinstance(test, ast.Compare)
        and len(test.ops) == 2
        and len(test.comparators) == 2
        and isinstance(test.ops[0], ast.LtE)
        and isinstance(test.ops[1], ast.Lt)
        and _is_zero_int(test.left)
    ):
        arr = _len_arg(test.comparators[1])
        if arr is not None:
            return arr, test.comparators[0]
    if isinstance(test, ast.BoolOp) and isinstance(test.op, ast.And) and len(test.values) == 2:
        idx1 = _match_ge_zero(test.values[0])
        lt_pair = _match_lt_len(test.values[1])
        if idx1 is not None and lt_pair is not None:
            arr, idx2 = lt_pair
            if ast.dump(idx1) == ast.dump(idx2):
                return arr, idx1
        lt_pair2 = _match_lt_len(test.values[0])
        idx3 = _match_ge_zero(test.values[1])
        if lt_pair2 is not None and idx3 is not None:
            arr, idx2 = lt_pair2
            if ast.dump(idx2) == ast.dump(idx3):
                return arr, idx3
    return None


def extract_range_len_guard(iter_expr: ast.expr) -> ast.expr | None:
    """Match `range(len(arr))` or `range(0, len(arr))` and return `arr`."""
    if (
        isinstance(iter_expr, ast.Call)
        and isinstance(iter_expr.func, ast.Name)
        and iter_expr.func.id == "range"
        and not iter_expr.keywords
    ):
        if len(iter_expr.args) == 1:
            return _len_arg(iter_expr.args[0])
        if len(iter_expr.args) == 2 and _is_zero_int(iter_expr.args[0]):
            return _len_arg(iter_expr.args[1])
    return None


def preserves_index_scope(items: ast.expr, index: ast.expr, body: list[ast.stmt]) -> bool:
    """True iff no variable referenced in `items` or `index` is rebound inside `body`."""
    names = {
        node.id
        for expr in (items, index)
        for node in ast.walk(expr)
        if isinstance(node, ast.Name)
    }
    for stmt in body:
        for node in ast.walk(stmt):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store) and node.id in names:
                return False
    return True


class _Stage2Analyzer:
    """Conservative AST checker for a single pure, total, immutable `pyspec` module."""

    def __init__(self, tree: ast.Module) -> None:
        self.tree = tree
        self.errors: list[CheckError] = []
        self.dataclasses: set[str] = set()
        self.dataclass_fields: dict[str, dict[str, str]] = {}
        self.dataclass_field_anns: dict[str, dict[str, ast.expr]] = {}
        self.dataclass_field_order: dict[str, list[str]] = {}
        self.sum_types: dict[str, list[str]] = {}
        self.variant_to_sum: dict[str, str] = {}
        self.func_defs: dict[str, ast.FunctionDef] = {}
        self.func_param_names: dict[str, list[str]] = {}
        self.func_returns: dict[str, str] = {}
        self.func_return_tuples: dict[str, list[str]] = {}
        self.const_types: dict[str, str] = {}
        self.const_anns: dict[str, ast.expr | None] = {}
        self.oracle_only: set[str] = set()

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
        self._collect_oracle_only()
        self._check_imports_and_globals()
        for name, fn in self.func_defs.items():
            if name in self.oracle_only:
                continue
            self._check_function(fn)
        effects = self._infer_effects()
        return self.errors, effects

    def _collect_oracle_only(self) -> None:
        """Identify Python-only `@oracle` functions and private helpers reachable solely from them."""
        oracle_roots: set[str] = set()
        spec_roots: set[str] = set()
        for name, fn in self.func_defs.items():
            decs = {_decorator_name(d) for d in fn.decorator_list}
            if "oracle" in decs:
                oracle_roots.add(name)
                if decs & {"target", "spec", "inductive", "lean_spec"}:
                    self._err(
                        "E_SOUNDNESS",
                        f"Function '{name}' cannot combine @oracle with @target, @spec, @inductive, or @lean_spec.",
                        fn,
                    )
            elif (
                decs & {"target", "spec", "inductive", "lean_spec", "requires", "ensures"}
            ) or not name.startswith("_"):
                spec_roots.add(name)
        if not oracle_roots:
            return

        refs: dict[str, set[str]] = {}
        for name, fn in self.func_defs.items():
            called: set[str] = set()
            for node in ast.walk(fn):
                if isinstance(node, ast.Name) and node.id in self.func_defs and node.id != name:
                    called.add(node.id)
            refs[name] = called

        def _closure(roots: set[str], stop: set[str] | None = None) -> set[str]:
            blocked = stop or set()
            seen: set[str] = set(roots)
            work = list(roots)
            while work:
                cur = work.pop()
                for nxt in refs.get(cur, ()):
                    if nxt not in seen and nxt not in blocked:
                        seen.add(nxt)
                        work.append(nxt)
            return seen

        spec_reachable = _closure(spec_roots, stop=oracle_roots)
        self.oracle_only = oracle_roots | (_closure(oracle_roots) - spec_reachable)

    def _collect_top_level(self) -> None:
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
                self.func_param_names[stmt.name] = [
                    a.arg for a in (stmt.args.posonlyargs + stmt.args.args)
                ]
                ret_head = _type_head(stmt.returns)
                self.func_returns[stmt.name] = ret_head or "unknown"
                self.func_return_tuples[stmt.name] = _tuple_return_heads(stmt.returns)
            elif isinstance(stmt, ast.AsyncFunctionDef):
                self._err("E_CONTROL_FLOW", "Async functions are not supported in pyspec.", stmt)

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

        for cls in class_nodes:
            field_types: dict[str, str] = {}
            field_anns: dict[str, ast.expr] = {}
            field_order: list[str] = []
            for item in cls.body:
                if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                    self._check_type_annotation(item.annotation)
                    fname = item.target.id
                    field_types[fname] = _type_head(item.annotation) or "unknown"
                    field_anns[fname] = item.annotation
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
            self.dataclass_field_anns[cls.name] = field_anns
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
                if _is_container_type(stmt.annotation):
                    self._err(
                        "E_SOUNDNESS",
                        f"Container global '{stmt.target.id}' is banned in pyspec.",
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
                self.const_anns[stmt.target.id] = stmt.annotation
                if stmt.value is not None:
                    if isinstance(stmt.value, (ast.List, ast.Dict, ast.Set)):
                        self._err(
                            "E_SOUNDNESS",
                            f"Container global '{stmt.target.id}' is banned in pyspec.",
                            stmt,
                        )
                    self._check_expr(stmt.value, self.const_types, self.const_anns, frozenset(), in_contract=False)
            elif isinstance(stmt, ast.Assign):
                if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                    self._err("E_SOUNDNESS", "Complex global assignments are banned.", stmt)
                    continue
                gname = stmt.targets[0].id
                if isinstance(stmt.value, (ast.List, ast.Dict, ast.Set)):
                    self._err(
                        "E_SOUNDNESS",
                        f"Container global '{gname}' is banned in pyspec.",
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
                if inferred in CONTAINER_BASES:
                    self._err(
                        "E_SOUNDNESS",
                        f"Container global '{gname}' is banned in pyspec.",
                        stmt,
                    )
                self.const_types[gname] = inferred
                self.const_anns[gname] = self._infer_expr_ann(stmt.value, self.const_anns)
                self._check_expr(stmt.value, self.const_types, self.const_anns, frozenset(), in_contract=False)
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
        var_anns: dict[str, ast.expr | None] = dict(self.const_anns)

        for arg in fn.args.args:
            if arg.annotation is None:
                self._err("E_TYPE", f"Parameter '{arg.arg}' requires a type annotation.", arg)
            else:
                self._check_type_annotation(arg.annotation)
                t = _type_head(arg.annotation) or "unknown"
                var_types[arg.arg] = t
                var_anns[arg.arg] = arg.annotation

        if fn.returns is None:
            self._err("E_TYPE", f"Function '{fn.name}' requires a return type annotation.", fn)
        else:
            self._check_type_annotation(fn.returns)

        dec_names = [_decorator_name(d) for d in fn.decorator_list]
        for dec in fn.decorator_list:
            dname = _decorator_name(dec)
            if dname not in PYSPEC_DECORATORS:
                self._err("E_SOUNDNESS", f"Unsupported decorator '@{dname}'.", dec)
            elif dname == "lean_spec" and isinstance(dec, ast.Call):
                self._err(
                    "E_SOUNDNESS",
                    "`@lean_spec` takes no arguments; use bare `@lean_spec` on a `@target` function.",
                    dec,
                )
            elif dname in {"requires", "ensures"} and isinstance(dec, ast.Call):
                for a in dec.args:
                    self._check_contract_expr(a, fn, var_types, var_anns)

        if "inductive" in dec_names:
            self._check_inductive_def(fn)
            return

        if _is_ellipsis_body(fn.body):
            return

        ret_type = _type_head(fn.returns) or "unknown"
        is_prop_spec = "spec" in dec_names and ret_type in {"Prop", "PropLike"}
        self._check_block(
            fn.body,
            var_types,
            var_anns,
            frozenset(),
            ret_type,
            in_loop=False,
            in_contract=is_prop_spec,
        )

    def _check_contract_expr(
        self,
        expr: ast.expr,
        fn: ast.FunctionDef,
        param_types: dict[str, str],
        param_anns: dict[str, ast.expr | None],
    ) -> None:
        if isinstance(expr, ast.Lambda):
            env = dict(param_types)
            anns = dict(param_anns)
            fn_param_types = [param_types.get(a.arg, "unknown") for a in fn.args.args]
            fn_param_anns = [param_anns.get(a.arg) for a in fn.args.args]
            ret_type = _type_head(fn.returns) or "unknown"
            for idx, larg in enumerate(expr.args.args):
                if idx < len(fn_param_types):
                    env[larg.arg] = fn_param_types[idx]
                    anns[larg.arg] = fn_param_anns[idx]
                else:
                    env[larg.arg] = ret_type
                    anns[larg.arg] = fn.returns
            self._check_expr(expr.body, env, anns, frozenset(), in_contract=True)
        else:
            self._check_expr(expr, param_types, param_anns, frozenset(), in_contract=True)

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
                self._check_strictly_positive(pred_name, expr.args[0], positive=not positive)
                self._check_strictly_positive(pred_name, expr.args[1], positive=positive)
                return
            if fname == "iff" and len(expr.args) == 2:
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

    def _infer_expr_ann(
        self, expr: ast.expr, var_anns: dict[str, ast.expr | None]
    ) -> ast.expr | None:
        if isinstance(expr, ast.Name):
            return var_anns.get(expr.id)
        if isinstance(expr, ast.Attribute):
            base_ann = self._infer_expr_ann(expr.value, var_anns)
            base_t = _type_head(base_ann)
            if base_t in self.dataclass_field_anns:
                return self.dataclass_field_anns[base_t].get(expr.attr)
            return None
        if isinstance(expr, ast.Subscript):
            base_ann = self._infer_expr_ann(expr.value, var_anns)
            if isinstance(expr.slice, ast.Slice):
                return base_ann
            return _subscript_elem_ann(base_ann, expr.slice)
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute) and expr.func.attr == "copy":
                return self._infer_expr_ann(expr.func.value, var_anns)
            if isinstance(expr.func, ast.Name):
                fname = expr.func.id
                if fname == "slice_list" and len(expr.args) == 3:
                    return self._infer_expr_ann(expr.args[0], var_anns)
                if fname == "get_opt" and len(expr.args) == 2:
                    elem = _subscript_elem_ann(self._infer_expr_ann(expr.args[0], var_anns))
                    if elem is not None:
                        return ast.Subscript(value=ast.Name(id="Optional"), slice=elem)
                if fname == "get_or" and len(expr.args) == 3:
                    return _subscript_elem_ann(self._infer_expr_ann(expr.args[0], var_anns)) or self._infer_expr_ann(expr.args[2], var_anns)
                if fname in {"safe_div", "safe_mod"}:
                    return ast.Subscript(value=ast.Name(id="Optional"), slice=ast.Name(id="int"))
                if fname in {"fdiv", "fmod", "len", "abs", "min", "max", "sum_range", "count_p"}:
                    return ast.Name(id="int")
                if fname == "list" and len(expr.args) == 1:
                    return self._infer_expr_ann(expr.args[0], var_anns)
                if fname in self.func_defs:
                    return self.func_defs[fname].returns
                if fname in self.dataclasses:
                    return ast.Name(id=fname)
            return None
        if isinstance(expr, ast.IfExp):
            return self._infer_expr_ann(expr.body, var_anns) or self._infer_expr_ann(
                expr.orelse, var_anns
            )
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            return self._infer_expr_ann(expr.left, var_anns) or self._infer_expr_ann(
                expr.right, var_anns
            )
        if isinstance(expr, ast.List) and expr.elts:
            elt_ann = self._infer_expr_ann(expr.elts[0], var_anns)
            if elt_ann is not None:
                return ast.Subscript(value=ast.Name(id="list"), slice=elt_ann)
        if isinstance(expr, ast.ListComp) and len(expr.generators) == 1:
            gen = expr.generators[0]
            comp_anns = dict(var_anns)
            if isinstance(gen.target, ast.Name):
                is_range = (
                    isinstance(gen.iter, ast.Call)
                    and isinstance(gen.iter.func, ast.Name)
                    and gen.iter.func.id == "range"
                )
                comp_anns[gen.target.id] = (
                    ast.Name(id="int")
                    if is_range
                    else _subscript_elem_ann(self._infer_expr_ann(gen.iter, var_anns))
                )
            elt_ann = self._infer_expr_ann(expr.elt, comp_anns)
            if elt_ann is not None:
                return ast.Subscript(value=ast.Name(id="list"), slice=elt_ann)
        if isinstance(expr, ast.Tuple):
            elem_anns = [self._infer_expr_ann(e, var_anns) for e in expr.elts]
            if elem_anns and all(a is not None for a in elem_anns):
                return ast.Subscript(
                    value=ast.Name(id="tuple"),
                    slice=ast.Tuple(elts=[a for a in elem_anns if a is not None]),
                )
        return None

    def _check_block(
        self,
        stmts: list[ast.stmt],
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        ret_type: str,
        *,
        in_loop: bool,
        in_contract: bool,
    ) -> None:
        cur_bounds = bounds
        for i, stmt in enumerate(stmts):
            if isinstance(stmt, ast.If):
                self._check_condition(stmt.test, var_types, var_anns, cur_bounds, in_contract=in_contract)
                then_types = dict(var_types)
                then_anns = dict(var_anns)
                else_types = dict(var_types)
                else_anns = dict(var_anns)
                then_bounds = cur_bounds
                else_bounds = cur_bounds

                pos_guard = extract_pos_array_guard(stmt.test)
                if pos_guard is not None:
                    items, idx = pos_guard
                    if preserves_index_scope(items, idx, stmt.body):
                        then_bounds = then_bounds | {(ast.dump(items), ast.dump(idx))}

                neg_guard = extract_neg_array_guard(stmt.test)
                continuation = stmts[i + 1 :]
                if neg_guard is not None:
                    items, idx = neg_guard
                    if stmt.orelse and preserves_index_scope(items, idx, stmt.orelse):
                        else_bounds = else_bounds | {(ast.dump(items), ast.dump(idx))}
                    elif (
                        not stmt.orelse
                        and _block_always_exits(stmt.body)
                        and preserves_index_scope(items, idx, continuation)
                    ):
                        cur_bounds = cur_bounds | {(ast.dump(items), ast.dump(idx))}

                self._check_block(
                    stmt.body,
                    then_types,
                    then_anns,
                    then_bounds,
                    ret_type,
                    in_loop=in_loop,
                    in_contract=in_contract,
                )
                self._check_block(
                    stmt.orelse,
                    else_types,
                    else_anns,
                    else_bounds,
                    ret_type,
                    in_loop=in_loop,
                    in_contract=in_contract,
                )
                then_exits = _block_always_exits(stmt.body)
                else_exits = _block_always_exits(stmt.orelse)
                if then_exits and not else_exits:
                    var_types.update(else_types)
                    var_anns.update(else_anns)
                elif else_exits and not then_exits:
                    var_types.update(then_types)
                    var_anns.update(then_anns)
                else:
                    for k in set(then_types) & set(else_types):
                        if k not in var_types and then_types[k] == else_types[k]:
                            var_types[k] = then_types[k]
                            var_anns[k] = then_anns.get(k) or else_anns.get(k)
                continue

            self._check_stmt(
                stmt,
                var_types,
                var_anns,
                cur_bounds,
                ret_type,
                in_loop=in_loop,
                in_contract=in_contract,
            )

    def _check_stmt(
        self,
        stmt: ast.stmt,
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        ret_type: str,
        *,
        in_loop: bool,
        in_contract: bool,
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
        if isinstance(stmt, ast.Raise):
            self._err(
                "E_PARTIAL",
                "`raise` is banned in pyspec (all pyspec functions must be total; return `Optional[T]` or a sum type instead).",
                stmt,
            )
            return
        if isinstance(stmt, (ast.Try, ast.With, ast.Delete, ast.ClassDef, ast.FunctionDef)):
            self._err(
                "E_CONTROL_FLOW",
                f"Statement '{type(stmt).__name__}' is not allowed inside pyspec functions.",
                stmt,
            )
            return
        if isinstance(stmt, ast.Expr):
            self._check_expr(stmt.value, var_types, var_anns, bounds, in_contract=in_contract)
            return
        if isinstance(stmt, ast.Return):
            if stmt.value is not None:
                self._check_expr(stmt.value, var_types, var_anns, bounds, in_contract=in_contract)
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
        if isinstance(stmt, ast.AnnAssign):
            self._check_type_annotation(stmt.annotation)
            if not isinstance(stmt.target, ast.Name):
                self._err("E_SOUNDNESS", "Only variable targets are allowed in annotated assignments.", stmt)
                return
            t = _type_head(stmt.annotation) or "unknown"
            if stmt.value is not None:
                self._check_assignment_rhs(
                    stmt.target.id,
                    stmt.value,
                    var_types,
                    var_anns,
                    bounds,
                    declared_type=t,
                    declared_ann=stmt.annotation,
                    in_contract=in_contract,
                )
            else:
                var_types[stmt.target.id] = t
                var_anns[stmt.target.id] = stmt.annotation
            return
        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1:
                self._err("E_SOUNDNESS", "Chained assignments (`a = b = ...`) are not supported in pyspec.", stmt)
                return
            target = stmt.targets[0]
            if isinstance(target, ast.Attribute):
                self._err("E_SOUNDNESS", "Attribute mutation / monkey-patching is banned in pyspec.", stmt)
                return
            if isinstance(target, ast.Subscript):
                self._err(
                    "E_MUTATION",
                    "In-place subscript assignment (`xs[i] = v`) is banned in pure immutable pyspec; construct a new list instead.",
                    stmt,
                )
                return
            if isinstance(target, ast.Name):
                self._check_assignment_rhs(
                    target.id,
                    stmt.value,
                    var_types,
                    var_anns,
                    bounds,
                    declared_type=var_types.get(target.id),
                    declared_ann=var_anns.get(target.id),
                    in_contract=in_contract,
                )
                return
            if isinstance(target, ast.Tuple):
                self._check_tuple_unpack(target, stmt.value, var_types, var_anns, bounds, in_contract=in_contract)
                return
            self._err("E_SOUNDNESS", f"Unsupported assignment target '{type(target).__name__}'.", target)
            return
        if isinstance(stmt, ast.AugAssign):
            if isinstance(stmt.target, ast.Attribute):
                self._err("E_SOUNDNESS", "Attribute mutation is banned in pyspec.", stmt)
                return
            if isinstance(stmt.target, ast.Subscript):
                self._err(
                    "E_MUTATION",
                    "In-place subscript augmented assignment (`xs[i] += v`) is banned in pure immutable pyspec.",
                    stmt,
                )
                return
            if not isinstance(stmt.target, ast.Name):
                self._err("E_SOUNDNESS", "Unsupported augmented assignment target.", stmt.target)
                return
            lhs_name = stmt.target.id
            lhs_t = var_types.get(lhs_name, "unknown")
            rhs_t = self._infer_expr_type(stmt.value, var_types)
            if isinstance(stmt.op, (ast.FloorDiv, ast.Mod)):
                op_sym = "//=" if isinstance(stmt.op, ast.FloorDiv) else "%="
                self._err(
                    "E_PARTIAL",
                    f"Partial operator '{op_sym}' is banned in pyspec; use total 'safe_div'/'safe_mod'/'fdiv'/'fmod'.",
                    stmt,
                )
                return
            if isinstance(stmt.op, ast.Div):
                self._err("E_TYPE", "True division `/=` (float) is banned in pyspec.", stmt)
                return
            if lhs_t == "bool" or rhs_t == "bool":
                self._err("E_BOOL_INT", "Arithmetic augmented assignment on `bool` is banned.", stmt)
            if lhs_t in CONTAINER_BASES or rhs_t in CONTAINER_BASES:
                self._err(
                    "E_MUTATION",
                    f"In-place container augmented assignment on '{lhs_name}' is banned in pure immutable pyspec; use `{lhs_name} = {lhs_name} + ...` instead.",
                    stmt,
                )
            self._check_expr(stmt.value, var_types, var_anns, bounds, in_contract=in_contract)
            return
        if isinstance(stmt, ast.While):
            self._check_condition(stmt.test, var_types, var_anns, bounds, in_contract=in_contract)
            body_types = dict(var_types)
            body_anns = dict(var_anns)
            self._check_block(
                stmt.body,
                body_types,
                body_anns,
                bounds,
                ret_type,
                in_loop=True,
                in_contract=in_contract,
            )
            return
        if isinstance(stmt, ast.For):
            if stmt.orelse:
                self._err("E_CONTROL_FLOW", "`for ... else` is not supported in pyspec.", stmt)
            if not isinstance(stmt.target, ast.Name):
                self._err("E_CONTROL_FLOW", "`for` loop target must be a single variable name.", stmt.target)
                return
            self._check_expr(stmt.iter, var_types, var_anns, bounds, in_contract=in_contract)
            is_range = (
                isinstance(stmt.iter, ast.Call)
                and isinstance(stmt.iter.func, ast.Name)
                and stmt.iter.func.id == "range"
            )
            elem_ann = (
                ast.Name(id="int")
                if is_range
                else _subscript_elem_ann(self._infer_expr_ann(stmt.iter, var_anns))
            )
            elem_t = _type_head(elem_ann) or ("int" if is_range else "unknown")
            loop_types = dict(var_types)
            loop_anns = dict(var_anns)
            loop_types[stmt.target.id] = elem_t
            loop_anns[stmt.target.id] = elem_ann
            loop_bounds = bounds
            range_arr = extract_range_len_guard(stmt.iter)
            if range_arr is not None:
                idx_node = ast.Name(id=stmt.target.id, ctx=ast.Load())
                if preserves_index_scope(range_arr, idx_node, stmt.body):
                    loop_bounds = loop_bounds | {(ast.dump(range_arr), ast.dump(idx_node))}
            self._check_block(
                stmt.body,
                loop_types,
                loop_anns,
                loop_bounds,
                ret_type,
                in_loop=True,
                in_contract=in_contract,
            )
            return
        if isinstance(stmt, ast.Match):
            self._check_expr(stmt.subject, var_types, var_anns, bounds, in_contract=in_contract)
            subj_t = self._infer_expr_type(stmt.subject, var_types)
            subj_ann = self._infer_expr_ann(stmt.subject, var_anns)
            for case in stmt.cases:
                case_types = dict(var_types)
                case_anns = dict(var_anns)
                self._check_match_pattern(case.pattern, subj_t, subj_ann, case_types, case_anns)
                if case.guard is not None:
                    self._check_condition(case.guard, case_types, case_anns, bounds, in_contract=in_contract)
                self._check_block(
                    case.body,
                    case_types,
                    case_anns,
                    bounds,
                    ret_type,
                    in_loop=in_loop,
                    in_contract=in_contract,
                )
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

    def _check_tuple_unpack(
        self,
        target: ast.Tuple,
        value: ast.expr,
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        *,
        in_contract: bool,
    ) -> None:
        self._check_expr(value, var_types, var_anns, bounds, in_contract=in_contract)
        elem_anns: list[ast.expr | None] = list(_tuple_elem_anns(self._infer_expr_ann(value, var_anns)))
        elem_types: list[str] = []
        if elem_anns:
            elem_types = [_type_head(a) or "unknown" for a in elem_anns]
        elif isinstance(value, ast.Call) and isinstance(value.func, ast.Name):
            elem_types = self.func_return_tuples.get(value.func.id, [])
        elif isinstance(value, ast.Tuple):
            elem_types = [self._infer_expr_type(e, var_types) for e in value.elts]
            elem_anns = [self._infer_expr_ann(e, var_anns) for e in value.elts]

        for idx, elt in enumerate(target.elts):
            if not isinstance(elt, ast.Name):
                self._err("E_SOUNDNESS", "Tuple unpacking target must be plain variable names.", elt)
            else:
                inferred_t = elem_types[idx] if idx < len(elem_types) else "unknown"
                var_types[elt.id] = inferred_t
                var_anns[elt.id] = elem_anns[idx] if idx < len(elem_anns) else None

    def _check_match_pattern(
        self,
        pat: ast.pattern,
        expected_type: str,
        expected_ann: ast.expr | None,
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
    ) -> None:
        if isinstance(pat, ast.MatchAs):
            if pat.pattern is not None:
                self._check_match_pattern(pat.pattern, expected_type, expected_ann, var_types, var_anns)
            if pat.name is not None:
                var_types[pat.name] = expected_type
                var_anns[pat.name] = expected_ann
            return
        if isinstance(pat, ast.MatchValue):
            self._check_expr(pat.value, var_types, var_anns, frozenset(), in_contract=False)
            return
        if isinstance(pat, ast.MatchSingleton):
            return
        if isinstance(pat, ast.MatchOr):
            for sub in pat.patterns:
                self._check_match_pattern(sub, expected_type, expected_ann, var_types, var_anns)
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
            f_anns = self.dataclass_field_anns.get(cls_name, {})
            if len(pat.patterns) > len(f_order):
                self._err(
                    "E_TYPE",
                    f"Too many positional patterns for '{cls_name}' (expected at most {len(f_order)}).",
                    pat,
                )
            for idx, sub in enumerate(pat.patterns):
                fname = f_order[idx] if idx < len(f_order) else ""
                ft = f_types.get(fname, "unknown")
                fa = f_anns.get(fname)
                self._check_match_pattern(sub, ft, fa, var_types, var_anns)
            for attr, sub in zip(pat.kwd_attrs, pat.kwd_patterns):
                if attr not in f_types:
                    self._err("E_TYPE", f"Unknown field '{attr}' on dataclass '{cls_name}'.", pat)
                    continue
                self._check_match_pattern(sub, f_types[attr], f_anns.get(attr), var_types, var_anns)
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
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        *,
        declared_type: str | None,
        declared_ann: ast.expr | None = None,
        in_contract: bool = False,
    ) -> None:
        rhs_t = self._infer_expr_type(rhs, var_types)
        if declared_type in {"int", "bool"} and rhs_t in {"int", "bool"} and declared_type != rhs_t:
            self._err(
                "E_BOOL_INT",
                f"Cannot assign `{rhs_t}` value to `{declared_type}` variable '{lhs}'.",
                rhs,
            )
        self._check_expr(rhs, var_types, var_anns, bounds, in_contract=in_contract)
        rhs_ann = declared_ann or self._infer_expr_ann(rhs, var_anns)
        var_types[lhs] = declared_type or _type_head(rhs_ann) or rhs_t
        var_anns[lhs] = rhs_ann

    def _check_condition(
        self,
        test: ast.expr,
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        *,
        in_contract: bool,
    ) -> None:
        self._check_expr(test, var_types, var_anns, bounds, in_contract=in_contract)
        test_t = self._infer_expr_type(test, var_types)
        if test_t == "int":
            self._err(
                "E_BOOL_INT",
                "Cannot use an `int` directly as a boolean condition; compare explicitly (e.g. `x != 0`).",
                test,
            )

    def _is_total_subscript(
        self,
        expr: ast.Subscript,
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
    ) -> bool:
        """True iff `expr` is a statically proven total subscript (`bounds`, constant tuple, or literal list)."""
        if isinstance(expr.slice, ast.Slice):
            return False
        if (ast.dump(expr.value), ast.dump(expr.slice)) in bounds:
            return True
        if isinstance(expr.slice, ast.Constant) and type(expr.slice.value) is int:
            idx = expr.slice.value
            if isinstance(expr.value, ast.List) and 0 <= idx < len(expr.value.elts):
                return True
            tuple_elems = _tuple_elem_anns(self._infer_expr_ann(expr.value, var_anns))
            if tuple_elems and 0 <= idx < len(tuple_elems):
                return True
        return False

    def _check_expr(
        self,
        expr: ast.expr,
        var_types: dict[str, str],
        var_anns: dict[str, ast.expr | None],
        bounds: frozenset[tuple[str, str]],
        *,
        in_contract: bool,
    ) -> None:
        if isinstance(expr, ast.Constant):
            if isinstance(expr.value, float):
                self._err("E_TYPE", "Floating-point literals are not supported in pyspec.", expr)
            return
        if isinstance(expr, ast.Name):
            if expr.id in BANNED_CALLS:
                self._err("E_SOUNDNESS", f"Reference to banned builtin '{expr.id}'.", expr)
            elif expr.id in self.oracle_only:
                self._err(
                    "E_SOUNDNESS",
                    f"Non-oracle code cannot reference Python-only @oracle function '{expr.id}'.",
                    expr,
                )
            return
        if isinstance(expr, ast.Lambda):
            if not in_contract:
                self._err(
                    "E_SOUNDNESS",
                    "Lambdas are only allowed inside specification contracts and higher-order predicates.",
                    expr,
                )
                return
            self._check_expr(expr.body, var_types, var_anns, bounds, in_contract=True)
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
            if isinstance(expr.func, ast.Attribute):
                attr = expr.func.attr
                if attr in MUTATING_METHODS:
                    self._err(
                        "E_MUTATION",
                        f"Mutating method '.{attr}()' is banned in pure immutable pyspec; use a list comprehension or pure concatenation instead.",
                        expr,
                    )
                self._check_expr(expr.func.value, var_types, var_anns, bounds, in_contract=in_contract)
            cname = _decorator_name(expr.func)
            if cname in BANNED_CALLS:
                self._err("E_SOUNDNESS", f"Call to '{cname}(...)' is banned in pyspec.", expr)
            elif isinstance(expr.func, ast.Name) and expr.func.id in self.oracle_only:
                self._err(
                    "E_SOUNDNESS",
                    f"Non-oracle code cannot call Python-only @oracle function '{expr.func.id}'.",
                    expr,
                )
            elif isinstance(expr.func, ast.Name) and expr.func.id in BANNED_TYPES:
                self._err(
                    "E_TYPE",
                    f"Constructor '{expr.func.id}(...)' is not supported in pyspec.",
                    expr,
                )
            ho_pred = cname in {"forall", "exists", "count_p", "exists_in_range", "forall_in_range"}
            for arg in expr.args:
                self._check_expr(arg, var_types, var_anns, bounds, in_contract=in_contract or ho_pred)
            for kw in expr.keywords:
                self._check_expr(kw.value, var_types, var_anns, bounds, in_contract=in_contract)
            return
        if isinstance(expr, ast.BinOp):
            self._check_expr(expr.left, var_types, var_anns, bounds, in_contract=in_contract)
            self._check_expr(expr.right, var_types, var_anns, bounds, in_contract=in_contract)
            lt = self._infer_expr_type(expr.left, var_types)
            rt = self._infer_expr_type(expr.right, var_types)
            if isinstance(expr.op, ast.Div):
                self._err(
                    "E_TYPE",
                    "True division `/` (float) is banned in pyspec; use total `safe_div(a, b)` or `fdiv(a, b)`.",
                    expr,
                )
            elif isinstance(expr.op, ast.FloorDiv):
                self._err(
                    "E_PARTIAL",
                    "Partial operator `//` is banned in pyspec; use total `safe_div(a, b)` or `fdiv(a, b)`.",
                    expr,
                )
            elif isinstance(expr.op, ast.Mod):
                self._err(
                    "E_PARTIAL",
                    "Partial operator `%` is banned in pyspec; use total `safe_mod(a, b)` or `fmod(a, b)`.",
                    expr,
                )
            elif isinstance(expr.op, (ast.BitAnd, ast.BitOr)) and (
                in_contract or lt == "Prop" or rt == "Prop"
            ):
                return
            elif lt == "bool" or rt == "bool":
                self._err(
                    "E_BOOL_INT",
                    "Arithmetic/bitwise operation on `bool` is banned (no int/bool conflation).",
                    expr,
                )
            return
        if isinstance(expr, ast.UnaryOp):
            self._check_expr(expr.operand, var_types, var_anns, bounds, in_contract=in_contract)
            ot = self._infer_expr_type(expr.operand, var_types)
            if isinstance(expr.op, (ast.UAdd, ast.USub)) and ot == "bool":
                self._err("E_BOOL_INT", "Unary arithmetic on `bool` is banned.", expr)
            if isinstance(expr.op, ast.Not) and ot == "int":
                self._err("E_BOOL_INT", "Logical `not` on `int` is banned; compare explicitly.", expr)
            return
        if isinstance(expr, ast.BoolOp):
            for v in expr.values:
                self._check_expr(v, var_types, var_anns, bounds, in_contract=in_contract)
                vt = self._infer_expr_type(v, var_types)
                if vt == "int":
                    self._err("E_BOOL_INT", "Boolean operator on `int` is banned.", v)
            return
        if isinstance(expr, ast.Compare):
            self._check_expr(expr.left, var_types, var_anns, bounds, in_contract=in_contract)
            prev_t = self._infer_expr_type(expr.left, var_types)
            for op, comp in zip(expr.ops, expr.comparators):
                self._check_expr(comp, var_types, var_anns, bounds, in_contract=in_contract)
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
            self._check_expr(expr.test, var_types, var_anns, bounds, in_contract=in_contract)
            if self._infer_expr_type(expr.test, var_types) == "int":
                self._err("E_BOOL_INT", "Ternary condition must be `bool`, not `int`.", expr.test)
            then_bounds = bounds
            else_bounds = bounds
            pos_guard = extract_pos_array_guard(expr.test)
            if pos_guard is not None:
                then_bounds = then_bounds | {(ast.dump(pos_guard[0]), ast.dump(pos_guard[1]))}
            neg_guard = extract_neg_array_guard(expr.test)
            if neg_guard is not None:
                else_bounds = else_bounds | {(ast.dump(neg_guard[0]), ast.dump(neg_guard[1]))}
            self._check_expr(expr.body, var_types, var_anns, then_bounds, in_contract=in_contract)
            self._check_expr(expr.orelse, var_types, var_anns, else_bounds, in_contract=in_contract)
            return
        if isinstance(expr, ast.Subscript):
            self._check_expr(expr.value, var_types, var_anns, bounds, in_contract=in_contract)
            if isinstance(expr.slice, ast.Slice):
                self._err(
                    "E_PARTIAL",
                    "Raw slicing `xs[a:b]` is banned in pyspec; use total `slice_list(xs, lo, hi)`.",
                    expr,
                )
                for part in (expr.slice.lower, expr.slice.upper, expr.slice.step):
                    if part is not None:
                        self._check_expr(part, var_types, var_anns, bounds, in_contract=in_contract)
            else:
                self._check_expr(expr.slice, var_types, var_anns, bounds, in_contract=in_contract)
                if self._infer_expr_type(expr.slice, var_types) == "bool":
                    self._err("E_BOOL_INT", "Indexing with `bool` is banned.", expr.slice)
                elif not in_contract and not self._is_total_subscript(expr, var_anns, bounds):
                    self._err(
                        "E_PARTIAL",
                        "Unguarded subscript indexing `xs[i]` is banned in pyspec; use `get_opt(xs, i)`, `get_or(xs, i, default)`, or guard with `0 <= i < len(xs)` / `for i in range(len(xs))`.",
                        expr,
                    )
            return
        if isinstance(expr, ast.ListComp):
            if len(expr.generators) != 1:
                self._err("E_CONTROL_FLOW", "List comprehensions in pyspec support a single `for` clause.", expr)
                return
            gen = expr.generators[0]
            if gen.is_async or not isinstance(gen.target, ast.Name):
                self._err("E_CONTROL_FLOW", "List comprehension target must be a single variable name.", expr)
                return
            self._check_expr(gen.iter, var_types, var_anns, bounds, in_contract=in_contract)
            is_range = (
                isinstance(gen.iter, ast.Call)
                and isinstance(gen.iter.func, ast.Name)
                and gen.iter.func.id == "range"
            )
            elem_ann = (
                ast.Name(id="int")
                if is_range
                else _subscript_elem_ann(self._infer_expr_ann(gen.iter, var_anns))
            )
            elem_t = _type_head(elem_ann) or ("int" if is_range else "unknown")
            env = dict(var_types)
            anns = dict(var_anns)
            env[gen.target.id] = elem_t
            anns[gen.target.id] = elem_ann
            comp_bounds = bounds
            range_arr = extract_range_len_guard(gen.iter)
            if range_arr is not None:
                idx_node = ast.Name(id=gen.target.id, ctx=ast.Load())
                comp_bounds = comp_bounds | {(ast.dump(range_arr), ast.dump(idx_node))}
            for cond in gen.ifs:
                self._check_condition(cond, env, anns, comp_bounds, in_contract=in_contract)
            self._check_expr(expr.elt, env, anns, comp_bounds, in_contract=in_contract)
            return
        if isinstance(expr, ast.GeneratorExp):
            env = dict(var_types)
            anns = dict(var_anns)
            for gen in expr.generators:
                self._check_expr(gen.iter, env, anns, bounds, in_contract=in_contract)
                if isinstance(gen.target, ast.Name):
                    is_range = (
                        isinstance(gen.iter, ast.Call)
                        and isinstance(gen.iter.func, ast.Name)
                        and gen.iter.func.id == "range"
                    )
                    elem_ann = (
                        ast.Name(id="int")
                        if is_range
                        else _subscript_elem_ann(self._infer_expr_ann(gen.iter, anns))
                    )
                    env[gen.target.id] = _type_head(elem_ann) or ("int" if is_range else "unknown")
                    anns[gen.target.id] = elem_ann
                for cond in gen.ifs:
                    self._check_expr(cond, env, anns, bounds, in_contract=in_contract)
            self._check_expr(expr.elt, env, anns, bounds, in_contract=in_contract)
            return
        if isinstance(expr, (ast.Dict, ast.Set, ast.SetComp, ast.DictComp)):
            self._err("E_TYPE", f"{type(expr).__name__} is not supported in pyspec.", expr)
            return
        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                self._check_expr(child, var_types, var_anns, bounds, in_contract=in_contract)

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
        if isinstance(expr, (ast.List, ast.ListComp)):
            return "list"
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
        if isinstance(expr, ast.IfExp):
            bt = self._infer_expr_type(expr.body, var_types)
            return bt if bt != "unknown" else self._infer_expr_type(expr.orelse, var_types)
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute):
                if expr.func.attr == "copy":
                    return self._infer_expr_type(expr.func.value, var_types)
                return "unknown"
            if isinstance(expr.func, ast.Name):
                fname = expr.func.id
                if fname in {"len", "abs", "min", "max", "sum_range", "count_p", "fdiv", "fmod"}:
                    return "int"
                if fname in {"safe_div", "safe_mod", "get_opt", "max_range", "min_range", "first_index_of"}:
                    return "Optional"
                if fname == "get_or" and len(expr.args) == 3:
                    return self._infer_expr_type(expr.args[2], var_types)
                if fname == "slice_list":
                    return "list"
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
                if fname in self.func_returns:
                    return self.func_returns[fname]
                if fname in self.dataclasses:
                    return fname
        return "unknown"

    def _infer_effects(self) -> dict[str, FunctionEffects]:
        callees: dict[str, set[str]] = {}
        meta_flags: dict[str, tuple[bool, bool, bool, bool]] = {}

        for name, fn in self.func_defs.items():
            is_oracle = name in self.oracle_only
            dec_names = {_decorator_name(d) for d in fn.decorator_list}
            is_ghost = (not is_oracle) and ("spec" in dec_names)
            is_inductive = (not is_oracle) and ("inductive" in dec_names)
            is_contract_only = (not is_oracle) and (is_inductive or _is_ellipsis_body(fn.body))
            meta_flags[name] = (is_contract_only, is_ghost, is_inductive, is_oracle)

            called: set[str] = set()
            if not is_oracle and not is_contract_only and not is_ghost:
                for node in _iter_value_nodes(fn.body):
                    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                        if node.func.id in self.func_defs:
                            called.add(node.func.id)
            callees[name] = called

        calls_abstract: dict[str, bool] = {name: False for name in self.func_defs}
        changed = True
        while changed:
            changed = False
            for name, cs in callees.items():
                for c in cs:
                    c_contract, _, c_ind, _ = meta_flags[c]
                    is_abstract_stub = c_contract and not c_ind
                    if (is_abstract_stub or calls_abstract[c]) and not calls_abstract[name]:
                        calls_abstract[name] = True
                        changed = True

        result: dict[str, FunctionEffects] = {}
        for name in self.func_defs:
            is_contract_only, is_ghost, is_inductive, is_oracle = meta_flags[name]
            result[name] = FunctionEffects(
                name=name,
                is_contract_only=is_contract_only,
                is_ghost=is_ghost,
                is_inductive=is_inductive,
                calls_contract_only=calls_abstract[name],
                is_oracle=is_oracle,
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
    """Return line numbers of contract-only (`...`) and `@inductive` defs."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return set()
    lines: set[int] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            decs = {_decorator_name(d) for d in stmt.decorator_list}
            if "inductive" in decs or _is_ellipsis_body(stmt.body):
                lines.add(stmt.lineno)
    return lines


def check_ast(source: str) -> tuple[list[CheckError], dict[str, FunctionEffects]]:
    """Run Stage 2 AST checks and authoring-mode inference on Python source text."""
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


def run_stage1_typecheck(
    file_path: Path,
    *,
    python_root: Path | None = None,
    allowed_empty_body_lines: set[int] | None = None,
) -> list[CheckError]:
    """Run Stage 1 static type checking via Astral `ty` on `file_path`."""
    repo_root = Path(__file__).resolve().parent.parent.parent.parent
    root = python_root or repo_root
    search_paths: list[Path] = [root]
    if python_root is None:
        for sub in (
            repo_root / "core" / "python",
            repo_root / "cli",
            repo_root / "examples" / "python",
        ):
            if sub.is_dir():
                search_paths.append(sub)

    env = dict(os.environ)
    existing = env.get("PYTHONPATH", "")
    prefix = os.pathsep.join(str(p) for p in search_paths)
    env["PYTHONPATH"] = f"{prefix}{os.pathsep}{existing}" if existing else prefix

    cmd = [
        *_find_ty_executable(),
        "check",
        "--project",
        str(root),
        "--python",
        sys.executable,
    ]
    for sp in search_paths:
        cmd.extend(["--extra-search-path", str(sp)])
    cmd.extend(
        [
            "--output-format",
            "concise",
            "--color",
            "never",
            "--no-progress",
            "--error-on-warning",
            "-c",
            "analysis.respect-type-ignore-comments=false",
        ]
    )
    for rule in TY_STRICT_RULES:
        cmd.extend(["--error", rule])
    cmd.append(str(file_path))

    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
    if proc.returncode == 0:
        return []

    allow_empty = allowed_empty_body_lines or set()
    errors: list[CheckError] = []
    combined = proc.stdout + "\n" + proc.stderr
    matched_any_diag = False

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


def check_file(
    file_path: str | Path,
    *,
    run_stage1: bool = True,
) -> CheckResult:
    """Run the full two-stage checker (Stage 1 `ty` + Stage 2 AST) on a Python file."""
    path = Path(file_path)
    source = path.read_text(encoding="utf-8")
    stage1_errors = (
        run_stage1_typecheck(
            path,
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
                allowed_empty_body_lines=_contract_only_def_lines(source),
            )
        finally:
            tmp_path.unlink(missing_ok=True)
    return CheckResult(
        stage1_errors=stage1_errors,
        stage2_errors=stage2_errors,
        effects=effects,
    )
