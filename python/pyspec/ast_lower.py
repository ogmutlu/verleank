"""Thin untrusted frontend adapter lowering CPython `ast.Module` into frozen `PyIR`.

Performs zero semantic transformations—only mechanical AST-to-`PyIR` data conversion so
that the self-hosted, Lean-verified `pyspec.transpiler_core` operates on pure frozen ADTs.
"""

from __future__ import annotations

import ast

from pyspec.transpiler_core import (
    CmpEq,
    CmpGe,
    CmpGt,
    CmpLe,
    CmpLt,
    CmpNe,
    ErrIndex,
    ErrKey,
    ErrValue,
    ErrZeroDiv,
    OpAdd,
    OpAnd,
    OpFloorDiv,
    OpMod,
    OpMul,
    OpOr,
    OpSub,
    PEBinOp,
    PEBool,
    PECall,
    PECmp,
    PEGet,
    PEInt,
    PELen,
    PEList,
    PENone,
    PESlice,
    PEStr,
    PEUnOp,
    PEVar,
    PSAppend,
    PSForRange,
    PSIf,
    PSLet,
    PSRaise,
    PSReturn,
    PSSet,
    PTBool,
    PTInt,
    PTList,
    PTNamed,
    PTOption,
    PTStr,
    PTUnit,
    PyBinOp,
    PyCmpOp,
    PyErrKind,
    PyExpr,
    PyFunc,
    PyModule,
    PyParam,
    PyStmt,
    PyType,
    UnNeg,
    UnNot,
)


class LowerError(Exception):
    """Raised when an AST construct lies outside the `PyIR` core subset."""


def lower_type_ast(ann: ast.expr | None) -> PyType:
    if ann is None or (isinstance(ann, ast.Constant) and ann.value is None):
        return PTUnit()
    if isinstance(ann, ast.Name):
        if ann.id == "int":
            return PTInt()
        if ann.id == "bool":
            return PTBool()
        if ann.id == "str":
            return PTStr()
        if ann.id == "None":
            return PTUnit()
        return PTNamed(ann.id)
    if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
        if ann.value.id in {"list", "Sequence", "Seq"}:
            return PTList(lower_type_ast(ann.slice))
        if ann.value.id == "Optional":
            return PTOption(lower_type_ast(ann.slice))
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        if isinstance(ann.right, ast.Constant) and ann.right.value is None:
            return PTOption(lower_type_ast(ann.left))
        if isinstance(ann.left, ast.Constant) and ann.left.value is None:
            return PTOption(lower_type_ast(ann.right))
    raise LowerError(f"Unsupported type annotation in PyIR: {ast.dump(ann)}")


def _lower_binop(op: ast.operator) -> PyBinOp:
    if isinstance(op, ast.Add):
        return OpAdd()
    if isinstance(op, ast.Sub):
        return OpSub()
    if isinstance(op, ast.Mult):
        return OpMul()
    if isinstance(op, ast.FloorDiv):
        return OpFloorDiv()
    if isinstance(op, ast.Mod):
        return OpMod()
    raise LowerError(f"Unsupported binary operator in PyIR: {type(op).__name__}")


def _lower_cmpop(op: ast.cmpop) -> PyCmpOp:
    if isinstance(op, (ast.Eq, ast.Is)):
        return CmpEq()
    if isinstance(op, (ast.NotEq, ast.IsNot)):
        return CmpNe()
    if isinstance(op, ast.Lt):
        return CmpLt()
    if isinstance(op, ast.LtE):
        return CmpLe()
    if isinstance(op, ast.Gt):
        return CmpGt()
    if isinstance(op, ast.GtE):
        return CmpGe()
    raise LowerError(f"Unsupported comparison operator in PyIR: {type(op).__name__}")


def _lower_err(exc: ast.expr | None) -> PyErrKind:
    name = ""
    if isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name):
        name = exc.func.id
    elif isinstance(exc, ast.Name):
        name = exc.id
    if name == "IndexError":
        return ErrIndex()
    if name == "ZeroDivisionError":
        return ErrZeroDiv()
    if name == "KeyError":
        return ErrKey()
    return ErrValue()


def lower_expr_ast(expr: ast.expr) -> PyExpr:
    if isinstance(expr, ast.Constant):
        if isinstance(expr.value, bool):
            return PEBool(expr.value)
        if isinstance(expr.value, int):
            return PEInt(expr.value)
        if isinstance(expr.value, str):
            return PEStr(expr.value)
        if expr.value is None:
            return PENone()
        raise LowerError(f"Unsupported constant in PyIR: {expr.value!r}")
    if isinstance(expr, ast.Name):
        return PEVar(expr.id)
    if isinstance(expr, ast.List):
        return PEList([lower_expr_ast(e) for e in expr.elts])
    if isinstance(expr, ast.BinOp):
        return PEBinOp(_lower_binop(expr.op), lower_expr_ast(expr.left), lower_expr_ast(expr.right))
    if isinstance(expr, ast.BoolOp):
        op: PyBinOp = OpAnd() if isinstance(expr.op, ast.And) else OpOr()
        acc = lower_expr_ast(expr.values[0])
        for nxt in expr.values[1:]:
            acc = PEBinOp(op, acc, lower_expr_ast(nxt))
        return acc
    if isinstance(expr, ast.UnaryOp):
        if isinstance(expr.op, ast.USub):
            return PEUnOp(UnNeg(), lower_expr_ast(expr.operand))
        if isinstance(expr.op, ast.UAdd):
            return lower_expr_ast(expr.operand)
        if isinstance(expr.op, ast.Not):
            return PEUnOp(UnNot(), lower_expr_ast(expr.operand))
        raise LowerError(f"Unsupported unary op in PyIR: {type(expr.op).__name__}")
    if isinstance(expr, ast.Compare):
        left_e = lower_expr_ast(expr.left)
        acc_cmp: PyExpr | None = None
        for cmp_op, comp in zip(expr.ops, expr.comparators):
            right_e = lower_expr_ast(comp)
            piece = PECmp(_lower_cmpop(cmp_op), left_e, right_e)
            acc_cmp = piece if acc_cmp is None else PEBinOp(OpAnd(), acc_cmp, piece)
            left_e = right_e
        assert acc_cmp is not None
        return acc_cmp
    if isinstance(expr, ast.Subscript):
        base = lower_expr_ast(expr.value)
        if isinstance(expr.slice, ast.Slice):
            has_lo = expr.slice.lower is not None
            lo_e = lower_expr_ast(expr.slice.lower) if expr.slice.lower is not None else PEInt(0)
            has_hi = expr.slice.upper is not None
            hi_e = lower_expr_ast(expr.slice.upper) if expr.slice.upper is not None else PEInt(0)
            return PESlice(base, has_lo, lo_e, has_hi, hi_e)
        return PEGet(base, lower_expr_ast(expr.slice))
    if isinstance(expr, ast.Call):
        if isinstance(expr.func, ast.Attribute) and expr.func.attr == "copy" and not expr.args:
            return lower_expr_ast(expr.func.value)
        if isinstance(expr.func, ast.Name):
            if expr.func.id == "len" and len(expr.args) == 1:
                return PELen(lower_expr_ast(expr.args[0]))
            return PECall(expr.func.id, [lower_expr_ast(a) for a in expr.args])
    raise LowerError(f"Unsupported expression in PyIR: {ast.dump(expr)}")


def lower_stmts_ast(stmts: list[ast.stmt]) -> list[PyStmt]:
    out: list[PyStmt] = []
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
            val = lower_expr_ast(stmt.value) if stmt.value is not None else PENone()
            out.append(PSReturn(val))
        elif isinstance(stmt, ast.Raise):
            out.append(PSRaise(_lower_err(stmt.exc)))
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            assert stmt.value is not None
            out.append(PSLet(stmt.target.id, lower_expr_ast(stmt.value)))
        elif isinstance(stmt, ast.Assign):
            target = stmt.targets[0]
            if isinstance(target, ast.Name):
                out.append(PSLet(target.id, lower_expr_ast(stmt.value)))
            elif isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name):
                out.append(
                    PSSet(target.value.id, lower_expr_ast(target.slice), lower_expr_ast(stmt.value))
                )
            else:
                raise LowerError(f"Unsupported assignment target in PyIR: {ast.dump(target)}")
        elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
            out.append(
                PSLet(
                    stmt.target.id,
                    PEBinOp(
                        _lower_binop(stmt.op),
                        PEVar(stmt.target.id),
                        lower_expr_ast(stmt.value),
                    ),
                )
            )
        elif (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Call)
            and isinstance(stmt.value.func, ast.Attribute)
            and isinstance(stmt.value.func.value, ast.Name)
            and stmt.value.func.attr == "append"
            and len(stmt.value.args) == 1
        ):
            out.append(PSAppend(stmt.value.func.value.id, lower_expr_ast(stmt.value.args[0])))
        elif isinstance(stmt, ast.If):
            out.append(
                PSIf(
                    lower_expr_ast(stmt.test),
                    lower_stmts_ast(stmt.body),
                    lower_stmts_ast(stmt.orelse),
                )
            )
        elif (
            isinstance(stmt, ast.For)
            and isinstance(stmt.target, ast.Name)
            and isinstance(stmt.iter, ast.Call)
            and isinstance(stmt.iter.func, ast.Name)
            and stmt.iter.func.id == "range"
        ):
            rargs = stmt.iter.args
            if len(rargs) == 1:
                lo_e: PyExpr = PEInt(0)
                hi_e = lower_expr_ast(rargs[0])
            elif len(rargs) == 2:
                lo_e = lower_expr_ast(rargs[0])
                hi_e = lower_expr_ast(rargs[1])
            else:
                raise LowerError("range() with step is not supported in PyIR.")
            out.append(PSForRange(stmt.target.id, lo_e, hi_e, lower_stmts_ast(stmt.body)))
        else:
            raise LowerError(f"Unsupported statement in PyIR: {ast.dump(stmt)}")
    return out


def lower_module_strict(tree: ast.Module, module_name: str = "Main") -> PyModule:
    """Strictly lower a Python `ast.Module` into `PyModule`, rejecting Slice 2 constructs.

    Permits only imports, module docstrings, and undecorated `def` functions whose types and
    bodies lie inside the formally verified `PyIR` core subset. Raises `LowerError` on any
    contracts (`@requires`/`@ensures`), `@dataclass`, `TypeAlias`, or unsupported statements.
    """
    funcs: list[PyFunc] = []
    for stmt in tree.body:
        if isinstance(stmt, (ast.Import, ast.ImportFrom)):
            continue
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ):
            continue
        if isinstance(stmt, ast.FunctionDef):
            if stmt.decorator_list:
                raise LowerError(
                    f"Decorated function '{stmt.name}' requires Slice 2 emitter (outside verified PyIR)."
                )
            if not stmt.body or (
                len(stmt.body) == 1
                and isinstance(stmt.body[0], ast.Expr)
                and isinstance(stmt.body[0].value, ast.Constant)
                and stmt.body[0].value.value is Ellipsis
            ):
                raise LowerError(
                    f"Contract-only stub '{stmt.name}' is outside verified executable PyIR."
                )
            params = [PyParam(a.arg, lower_type_ast(a.annotation)) for a in stmt.args.args]
            ret_ty = lower_type_ast(stmt.returns)
            body = lower_stmts_ast(stmt.body)
            funcs.append(PyFunc(stmt.name, params, ret_ty, body))
            continue
        raise LowerError(
            f"Top-level construct {type(stmt).__name__} is outside verified PyIR core."
        )
    if not funcs:
        raise LowerError("Module contains no functions for verified PyIR lowering.")
    return PyModule(module_name, funcs)


def lower_source_to_pyir(source: str, module_name: str = "Main") -> PyModule:
    """Parse Python source into frozen `PyModule` IR."""
    tree = ast.parse(source)
    funcs: list[PyFunc] = []
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            params = [PyParam(a.arg, lower_type_ast(a.annotation)) for a in stmt.args.args]
            ret_ty = lower_type_ast(stmt.returns)
            body = lower_stmts_ast(stmt.body)
            funcs.append(PyFunc(stmt.name, params, ret_ty, body))
    return PyModule(module_name, funcs)
