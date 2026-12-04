import Std.Data.String.ToNat
import SpecCore
import PyCompat
import GeneratedSpecs.TranspilerCore

/-!
# Phase 2.5: Formal Verification of the Self-Hosted `TranspilerCore`

Mechanically proves compiler soundness and big-step semantic preservation directly on
`GeneratedSpecs.TranspilerCore`, which was auto-transpiled from `python/pyspec/transpiler_core.py`:

1. **`transpile_module_no_raw_divmod`**: Python `//` and `%` (`OpFloorDiv`, `OpMod`) are NEVER
   emitted as raw pure `LEBinOp` operations; they are always lowered to `MOPyDiv`/`MOPyMod`.
2. **`lower_expr_pure_no_lifting`** & **`transpile_module_boundary_sound`**: Pure `PyIR`
   expressions emit zero monadic lifts, and pure `PyIR` modules never set `imports_pycompat`
   nor emit any `PyCompat` constructs (`LSBind`, `LSThrow`, `LEPySlice`, `LTExcept`).
3. **`lower_expr_preserves_semantics`**: Full big-step semantic preservation (exact `Val` AND
   exact left-to-right `PyError` short-circuiting under `PyCompat.pyDiv`/`pyMod`/`pyGet`/`pySlice`)
   for all 13 `PyExpr` constructors under Stage-1 pure totality.
-/

namespace Benchmarks.TranspilerProof

open SpecCore PyCompat GeneratedSpecs.TranspilerCore

/-! ## Generic `Id` `forIn` / `Array` unfolding helpers -/

private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl
private theorem id_bind_eq {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl

private theorem forIn_id_foldl {α β : Type} (xs : Array α) (init : β) (step : α → β → β) :
    forIn (m := Id) xs init (fun x s => ForInStep.yield (step x s)) =
      xs.toList.foldl (fun s x => step x s) init := by
  change (forIn (m := Id) xs init (fun x s => pure (ForInStep.yield (step x s)))).run = _
  rw [← Array.forIn_toList]
  induction xs.toList generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
    exact ih (step a init)

private theorem forIn_bool_or {α : Type} (xs : Array α) (p : α → Bool) (init : Bool) :
    forIn (m := Id) xs init (fun x s =>
      if p x = true then ForInStep.yield true else ForInStep.yield s) =
      xs.toList.foldl (fun s x => s || p x) init := by
  change (forIn (m := Id) xs init (fun x s =>
    if p x = true then pure (ForInStep.yield true) else pure (ForInStep.yield s))).run = _
  rw [← Array.forIn_toList]
  induction xs.toList generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
    cases p a <;> cases init <;> simp [ih]

private theorem foldl_or_eq_false {α : Type} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun s x => s || p x) init = false ↔ init = false ∧ ∀ x ∈ l, p x = false := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih]
    cases init <;> cases p a <;> simp

private theorem mem_push_toList {α : Type} {xs : Array α} {a x : α} :
    x ∈ (xs.push a).toList ↔ x ∈ xs.toList ∨ x = a := by
  simp [Array.toList_push]

private theorem sizeOf_mem_array {α : Type} [SizeOf α] {xs : Array α} {x : α} (hx : x ∈ xs.toList) :
    sizeOf x < sizeOf xs := by
  have h1 : sizeOf x < sizeOf xs.toList := List.sizeOf_lt_of_mem hx
  have h2 : sizeOf xs.toList < sizeOf xs := by cases xs; simp +arith
  omega

private theorem sizeOf_mem_arm {α : Type} [SizeOf α]
    {arms : Array (PyPattern × Array α)} {arm : PyPattern × Array α} {x : α}
    (ha : arm ∈ arms.toList) (hx : x ∈ arm.2.toList) : sizeOf x < sizeOf arms := by
  have haSize := sizeOf_mem_array ha
  have hxSize := sizeOf_mem_array hx
  cases arm
  simp +arith at *
  omega

private theorem tmp_name_spec_inj {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : tmp_name_spec a = tmp_name_spec b) : a = b := by
  unfold tmp_name_spec at h
  have h1 : toString a = toString b := by
    have hchars := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at hchars
    exact String.toList_injective hchars
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change Int.repr (Int.ofNat m) = Int.repr (Int.ofNat n) at h1
      simp only [Int.repr, Nat.repr_inj] at h1
      rw [h1]
    | negSucc _ => omega
  | negSucc _ => omega

/-! ## Structural safety predicates on `LeanIR` -/

/-- No raw `OpFloorDiv` or `OpMod` inside a pure `LEBinOp`. -/
def LeanExprNoRawDivMod : LeanExpr → Prop
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone | .LEVar _ => True
  | .LEBinOp op l r =>
      op ≠ PyBinOp.OpFloorDiv ∧ op ≠ PyBinOp.OpMod ∧ LeanExprNoRawDivMod l ∧ LeanExprNoRawDivMod r
  | .LEUnOp _ o | .LEAscribe o _ => LeanExprNoRawDivMod o
  | .LECmp _ l r => LeanExprNoRawDivMod l ∧ LeanExprNoRawDivMod r
  | .LEPySlice a _ lo _ hi => LeanExprNoRawDivMod a ∧ LeanExprNoRawDivMod lo ∧ LeanExprNoRawDivMod hi
  | .LESizeInt a => LeanExprNoRawDivMod a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoRawDivMod x
  | .LECall _ args | .LEApply _ args => ∀ x ∈ args.toList, LeanExprNoRawDivMod x
termination_by e => sizeOf e
decreasing_by
  all_goals
    try (have := sizeOf_mem_array ‹_›; simp +arith at *; omega)
    try (simp +arith)

def LeanMonadicOpNoRawDivMod : LeanMonadicOp → Prop
  | .MOPyDiv l r => LeanExprNoRawDivMod l ∧ LeanExprNoRawDivMod r
  | .MOPyMod l r => LeanExprNoRawDivMod l ∧ LeanExprNoRawDivMod r
  | .MOPyGet a i => LeanExprNoRawDivMod a ∧ LeanExprNoRawDivMod i
  | .MOPySet _ i v => LeanExprNoRawDivMod i ∧ LeanExprNoRawDivMod v

def LeanStmtNoRawDivMod : LeanStmt → Prop
  | .LSBind _ op => LeanMonadicOpNoRawDivMod op
  | .LSAssign _ v => LeanExprNoRawDivMod v
  | .LSPush _ v => LeanExprNoRawDivMod v
  | .LSIf c tb eb =>
      LeanExprNoRawDivMod c ∧
      (∀ s ∈ tb.toList, LeanStmtNoRawDivMod s) ∧
      (∀ s ∈ eb.toList, LeanStmtNoRawDivMod s)
  | .LSBool _ _ left rhs right =>
      LeanExprNoRawDivMod left ∧ LeanExprNoRawDivMod right ∧
      (∀ s ∈ rhs.toList, LeanStmtNoRawDivMod s)
  | .LSForRange _ lo hi body =>
      LeanExprNoRawDivMod lo ∧ LeanExprNoRawDivMod hi ∧
      (∀ s ∈ body.toList, LeanStmtNoRawDivMod s)
  | .LSForElem _ items body =>
      LeanExprNoRawDivMod items ∧
      (∀ s ∈ body.toList, LeanStmtNoRawDivMod s)
  | .LSMatch subject arms =>
      LeanExprNoRawDivMod subject ∧
      (∀ arm ∈ arms.toList, ∀ s ∈ arm.2.toList, LeanStmtNoRawDivMod s)
  | .LSWhile checks cond ranks measure body =>
      LeanExprNoRawDivMod cond ∧ LeanExprNoRawDivMod measure ∧
      (∀ s ∈ checks.toList, LeanStmtNoRawDivMod s) ∧ (∀ s ∈ ranks.toList, LeanStmtNoRawDivMod s) ∧
      (∀ s ∈ body.toList, LeanStmtNoRawDivMod s)
  | .LSReturn v => LeanExprNoRawDivMod v
  | .LSThrow _ => True
termination_by s => sizeOf s
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]


def LeanFuncNoRawDivMod (f : LeanFunc) : Prop :=
  (∀ s ∈ f.body.toList, LeanStmtNoRawDivMod s) ∧
  ∀ v ∈ f.variants.toList, LeanExprNoRawDivMod v.2 ∧
    ∀ s ∈ v.1.toList, LeanStmtNoRawDivMod s

def LeanModuleNoRawDivMod (m : LeanModule) : Prop :=
  ∀ f ∈ m.funcs.toList, LeanFuncNoRawDivMod f

def LeanTypeNoExcept : LeanType → Prop
  | .LTExcept _ => False
  | .LTArray e => LeanTypeNoExcept e
  | .LTOption e => LeanTypeNoExcept e
  | .LTPair l r => LeanTypeNoExcept l ∧ LeanTypeNoExcept r
  | _ => True

/-- Expression uses zero `PyCompat` constructs (no `LEPySlice`, no `OpFloorDiv`/`OpMod`). -/
def LeanExprNoPyCompat : LeanExpr → Prop
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone | .LEVar _ => True
  | .LEBinOp op l r =>
      op ≠ PyBinOp.OpFloorDiv ∧ op ≠ PyBinOp.OpMod ∧ LeanExprNoPyCompat l ∧ LeanExprNoPyCompat r
  | .LEUnOp _ o => LeanExprNoPyCompat o
  | .LEAscribe o t => LeanExprNoPyCompat o ∧ LeanTypeNoExcept t
  | .LECmp _ l r => LeanExprNoPyCompat l ∧ LeanExprNoPyCompat r
  | .LEPySlice _ _ _ _ _ => False
  | .LESizeInt a => LeanExprNoPyCompat a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoPyCompat x
  | .LECall _ args | .LEApply _ args => ∀ x ∈ args.toList, LeanExprNoPyCompat x
termination_by e => sizeOf e
decreasing_by
  all_goals
    try (have := sizeOf_mem_array ‹_›; simp +arith at *; omega)
    try (simp +arith)

/-- Statement uses zero `PyCompat` constructs (no `LSBind`, no `LSThrow`, pure subexpressions). -/
def LeanStmtNoPyCompat : LeanStmt → Prop
  | .LSBind _ _ => False
  | .LSAssign _ v => LeanExprNoPyCompat v
  | .LSPush _ v => LeanExprNoPyCompat v
  | .LSIf c tb eb =>
      LeanExprNoPyCompat c ∧
      (∀ s ∈ tb.toList, LeanStmtNoPyCompat s) ∧
      (∀ s ∈ eb.toList, LeanStmtNoPyCompat s)
  | .LSBool _ _ _ _ _ => False
  | .LSForRange _ lo hi body =>
      LeanExprNoPyCompat lo ∧ LeanExprNoPyCompat hi ∧
      (∀ s ∈ body.toList, LeanStmtNoPyCompat s)
  | .LSForElem _ items body =>
      LeanExprNoPyCompat items ∧
      (∀ s ∈ body.toList, LeanStmtNoPyCompat s)
  | .LSMatch subject arms =>
      LeanExprNoPyCompat subject ∧
      (∀ arm ∈ arms.toList, ∀ s ∈ arm.2.toList, LeanStmtNoPyCompat s)
  | .LSWhile checks cond ranks measure body =>
      LeanExprNoPyCompat cond ∧ LeanExprNoPyCompat measure ∧
      (∀ s ∈ checks.toList, LeanStmtNoPyCompat s) ∧ (∀ s ∈ ranks.toList, LeanStmtNoPyCompat s) ∧
      (∀ s ∈ body.toList, LeanStmtNoPyCompat s)
  | .LSReturn v => LeanExprNoPyCompat v
  | .LSThrow _ => False
termination_by s => sizeOf s
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]



def LeanFuncNoPyCompat (f : LeanFunc) : Prop :=
  f.is_fallible = false ∧
  LeanTypeNoExcept f.ret_ty ∧
  (∀ s ∈ f.body.toList, LeanStmtNoPyCompat s) ∧
  ∀ v ∈ f.variants.toList, v.1 = #[] ∧ LeanExprNoPyCompat v.2

/-! ## Theorem 1: Floored Division / Modulo Soundness (`no_raw_divmod`) -/

private theorem foldl_lower_expr_no_raw_divmod (xs : List PyExpr)
    (hxs : ∀ e ∈ xs, ∀ nt,
      (∀ s ∈ (lower_expr_spec e nt).2.1.toList, LeanStmtNoRawDivMod s) ∧
      LeanExprNoRawDivMod (lower_expr_spec e nt).2.2)
    (nt0 : Int) (st0 : Array LeanStmt) (es0 : Array LeanExpr)
    (hst0 : ∀ s ∈ st0.toList, LeanStmtNoRawDivMod s)
    (hes0 : ∀ e ∈ es0.toList, LeanExprNoRawDivMod e) :
    let res := xs.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
      let p := lower_expr_spec x acc.1
      (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt0, st0, es0)
    (∀ s ∈ res.2.1.toList, LeanStmtNoRawDivMod s) ∧
    (∀ e ∈ res.2.2.toList, LeanExprNoRawDivMod e) := by
  induction xs generalizing nt0 st0 es0 with
  | nil => exact ⟨hst0, hes0⟩
  | cons a t ih =>
    have ha := hxs a (List.mem_cons_self ..) nt0
    apply ih (fun e he => hxs e (List.mem_cons_of_mem _ he))
    · intro s hs
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hst0 s hs
      · exact ha.1 s hs
    · intro e he
      rw [mem_push_toList] at he
      rcases he with he | rfl
      · exact hes0 e he
      · exact ha.2

theorem lower_expr_no_raw_divmod (e : PyExpr) (nt : Int) :
    (∀ s ∈ (lower_expr_spec e nt).2.1.toList, LeanStmtNoRawDivMod s) ∧
    LeanExprNoRawDivMod (lower_expr_spec e nt).2.2 := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold lower_expr_spec
    simp [Id.run, id_pure_eq, LeanExprNoRawDivMod]
  | .PEBinOp op l r =>
    have ihl := lower_expr_no_raw_divmod l nt
    have ihr := lower_expr_no_raw_divmod r (lower_expr_spec l nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases op with
    | OpFloorDiv =>
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; trivial⟩
      simp only [Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
      rcases hs with (hs | hs) | rfl
      · exact ihl.1 s hs
      · exact ihr.1 s hs
      · unfold LeanStmtNoRawDivMod; exact ⟨ihl.2, ihr.2⟩
    | OpMod =>
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; trivial⟩
      simp only [Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
      rcases hs with (hs | hs) | rfl
      · exact ihl.1 s hs
      · exact ihr.1 s hs
      · unfold LeanStmtNoRawDivMod; exact ⟨ihl.2, ihr.2⟩
    | OpAnd | OpOr =>
      simp only [lower_bool_binop_spec, Id.run, id_pure_eq, Array.empty_append]
      split
      · exact ⟨ihl.1, by simp [LeanExprNoRawDivMod, ihl.2, ihr.2]⟩
      · refine ⟨?_, by simp [LeanExprNoRawDivMod]⟩
        intro s hs
        rw [mem_push_toList] at hs
        rcases hs with hs | rfl
        · exact ihl.1 s hs
        · simpa only [LeanStmtNoRawDivMod] using And.intro ihl.2 (And.intro ihr.2 ihr.1)
    | OpAdd | OpSub | OpMul =>
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨(fun h => by cases h), (fun h => by cases h), ihl.2, ihr.2⟩⟩
      simp only [Array.empty_append, Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihl.1 s hs
      · exact ihr.1 s hs
  | .PEUnOp _ o | .PEAscribe o _ =>
    have iho := lower_expr_no_raw_divmod o nt
    unfold lower_expr_spec
    simpa [Id.run, id_pure_eq, id_bind_eq, LeanExprNoRawDivMod] using iho
  | .PECmp op l r =>
    have ihl := lower_expr_no_raw_divmod l nt
    have ihr := lower_expr_no_raw_divmod r (lower_expr_spec l nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨ihl.2, ihr.2⟩⟩
    simp only [Array.empty_append, Array.toList_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ihl.1 s hs
    · exact ihr.1 s hs
  | .PEGet a i =>
    have iha := lower_expr_no_raw_divmod a nt
    have ihi := lower_expr_no_raw_divmod i (lower_expr_spec a nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; trivial⟩
    simp only [Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha.1 s hs
    · exact ihi.1 s hs
    · unfold LeanStmtNoRawDivMod; exact ⟨iha.2, ihi.2⟩
  | .PESlice a has_lo lo has_hi hi =>
    have iha := lower_expr_no_raw_divmod a nt
    have ihlo := fun k => lower_expr_no_raw_divmod lo k
    have ihhi := fun k => lower_expr_no_raw_divmod hi k
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases has_lo <;> cases has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte, Array.empty_append]
    · exact ⟨iha.1, by unfold LeanExprNoRawDivMod; exact ⟨iha.2, by unfold LeanExprNoRawDivMod; trivial, by unfold LeanExprNoRawDivMod; trivial⟩⟩
    · have hh := ihhi (lower_expr_spec a nt).1
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨iha.2, by unfold LeanExprNoRawDivMod; trivial, hh.2⟩⟩
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact iha.1 s hs
      · exact hh.1 s hs
    · have hl := ihlo (lower_expr_spec a nt).1
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨iha.2, hl.2, by unfold LeanExprNoRawDivMod; trivial⟩⟩
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact iha.1 s hs
      · exact hl.1 s hs
    · have hl := ihlo (lower_expr_spec a nt).1
      have hh := ihhi (lower_expr_spec lo (lower_expr_spec a nt).1).1
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨iha.2, hl.2, hh.2⟩⟩
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · exact iha.1 s hs
      · exact hl.1 s hs
      · exact hh.1 s hs
  | .PELen a =>
    have iha := lower_expr_no_raw_divmod a nt
    unfold lower_expr_spec
    simpa [Id.run, id_pure_eq, id_bind_eq, LeanExprNoRawDivMod] using iha
  | .PEList elems =>
    have hxs : ∀ x ∈ elems.toList, ∀ k,
        (∀ s ∈ (lower_expr_spec x k).2.1.toList, LeanStmtNoRawDivMod s) ∧
        LeanExprNoRawDivMod (lower_expr_spec x k).2.2 :=
      fun x hx k => lower_expr_no_raw_divmod x k
    have hfold := foldl_lower_expr_no_raw_divmod elems.toList hxs nt #[] #[] (by simp) (by simp)
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl elems (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc =>
        let p := lower_expr_spec x acc.1
        (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    exact ⟨hfold.1, by unfold LeanExprNoRawDivMod; exact hfold.2⟩
  | .PECall _ args | .PEApply _ args =>
    have hxs : ∀ x ∈ args.toList, ∀ k,
        (∀ s ∈ (lower_expr_spec x k).2.1.toList, LeanStmtNoRawDivMod s) ∧
        LeanExprNoRawDivMod (lower_expr_spec x k).2.2 :=
      fun x hx k => lower_expr_no_raw_divmod x k
    have hfold := foldl_lower_expr_no_raw_divmod args.toList hxs nt #[] #[] (by simp) (by simp)
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc =>
        let p := lower_expr_spec x acc.1
        (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    exact ⟨hfold.1, by unfold LeanExprNoRawDivMod; exact hfold.2⟩
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

private theorem foldl_lower_stmt_all (P : LeanStmt → Prop) (xs : List PyStmt)
    (hxs : ∀ st ∈ xs, ∀ nt, ∀ s ∈ (lower_stmt_spec st nt).2.toList, P s)
    (nt0 : Int) (acc0 : Array LeanStmt)
    (hacc0 : ∀ s ∈ acc0.toList, P s) :
    let res := xs.foldl (fun (acc : Int × Array LeanStmt) st =>
      let p := lower_stmt_spec st acc.1
      (p.1, acc.2 ++ p.2)) (nt0, acc0)
    ∀ s ∈ res.2.toList, P s := by
  induction xs generalizing nt0 acc0 with
  | nil => exact hacc0
  | cons a t ih =>
    have ha := hxs a (List.mem_cons_self ..) nt0
    apply ih (fun st hst => hxs st (List.mem_cons_of_mem _ hst))
    intro s hs
    simp only [Array.toList_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact hacc0 s hs
    · exact ha s hs

private abbrev PyArm := PyPattern × Array PyStmt
private abbrev LeanArm := PyPattern × Array LeanStmt

private def lowerBlock (body : Array PyStmt) (nt : Int) : Int × Array LeanStmt :=
  body.toList.foldl
    (fun (acc : Int × Array LeanStmt) st =>
      let p := lower_stmt_spec st acc.1
      (p.1, acc.2 ++ p.2)) (nt, #[])

private def lowerArm (acc : Int × Array LeanArm) (arm : PyArm) : Int × Array LeanArm :=
  let p := lowerBlock arm.2 acc.1
  (p.1, acc.2.push (arm.1, p.2))

private theorem lowerStmtMatch_eq (subject : PyExpr) (arms : Array PyArm) (nt : Int) :
    lower_stmt_spec (.PSMatch subject arms) nt =
      let (nt1, lifted, subject') := lower_expr_spec subject nt
      let (nt2, arms') := arms.toList.foldl lowerArm (nt1, #[])
      (nt2, lifted.push (.LSMatch subject' arms')) := by
  unfold lower_stmt_spec
  simp only [Id.run, id_pure_eq, id_bind_eq, Array.empty_append, forIn_id_foldl]
  rfl

private theorem foldl_lower_arm_all (P : LeanStmt → Prop) (arms : List PyArm)
    (h : ∀ a ∈ arms, ∀ st ∈ a.2.toList, ∀ k, ∀ s ∈ (lower_stmt_spec st k).2.toList, P s)
    (acc : Int × Array LeanArm) (hacc : ∀ a ∈ acc.2.toList, ∀ st ∈ a.2.toList, P st) :
    ∀ a ∈ (arms.foldl lowerArm acc).2.toList, ∀ st ∈ a.2.toList, P st := by
  induction arms generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    apply ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro x hx st hst
    simp only [lowerArm, mem_push_toList] at hx
    rcases hx with hx | rfl
    · exact hacc x hx st hst
    · exact foldl_lower_stmt_all P a.2.toList (h a (List.mem_cons_self ..))
        acc.1 #[] (by simp) st hst

private theorem stmtUsesPyCompat_match_eq (subject : PyExpr) (arms : Array PyArm) :
    stmt_uses_pycompat_spec (.PSMatch subject arms) =
      arms.toList.foldl (fun b a => a.2.toList.foldl (fun c s => c || stmt_uses_pycompat_spec s) b)
        (expr_uses_pycompat_spec subject) := by
  conv => lhs; unfold stmt_uses_pycompat_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  rw [forIn_id_foldl]
  simp only [forIn_bool_or]

private theorem stmtIsFallible_match_eq (subject : PyExpr) (arms : Array PyArm) :
    stmt_is_fallible_spec (.PSMatch subject arms) =
      arms.toList.foldl (fun b a => a.2.toList.foldl (fun c s => c || stmt_is_fallible_spec s) b)
        (expr_is_fallible_spec subject) := by
  conv => lhs; unfold stmt_is_fallible_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  rw [forIn_id_foldl]
  simp only [forIn_bool_or]

private theorem foldl_arm_or_eq_false (arms : List PyArm) (p : PyStmt → Bool) (init : Bool) :
    arms.foldl (fun b a => a.2.toList.foldl (fun c s => c || p s) b) init = false ↔
      init = false ∧ ∀ a ∈ arms, ∀ s ∈ a.2.toList, p s = false := by
  induction arms generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, foldl_or_eq_false, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem lower_stmt_no_raw_divmod (st : PyStmt) (nt : Int) :
    ∀ s ∈ (lower_stmt_spec st nt).2.toList, LeanStmtNoRawDivMod s := by
  match st with
  | .PSLet name val =>
    have hv := lower_expr_no_raw_divmod val nt
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · exact hv.1 s hs
    · unfold LeanStmtNoRawDivMod; exact hv.2
  | .PSSet arr idx val =>
    have hv := lower_expr_no_raw_divmod val nt
    have hi := lower_expr_no_raw_divmod idx (lower_expr_spec val nt).1
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | rfl
    · exact hv.1 s hs
    · exact hi.1 s hs
    · unfold LeanStmtNoRawDivMod; exact ⟨hi.2, hv.2⟩
  | .PSAppend arr val =>
    have hv := lower_expr_no_raw_divmod val nt
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · exact hv.1 s hs
    · unfold LeanStmtNoRawDivMod; exact hv.2
  | .PSIf cond tb eb =>
    have hc := lower_expr_no_raw_divmod cond nt
    have htb : ∀ x ∈ tb.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoRawDivMod s :=
      fun x hx k => lower_stmt_no_raw_divmod x k
    have heb : ∀ x ∈ eb.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoRawDivMod s :=
      fun x hx k => lower_stmt_no_raw_divmod x k
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hl1 := forIn_id_foldl tb ((lower_expr_spec cond nt).1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl1]
    let resT := tb.toList.foldl (fun (acc : Int × Array LeanStmt) x =>
      let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2)) ((lower_expr_spec cond nt).1, #[])
    have hl2 := forIn_id_foldl eb (resT.1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl2]
    have hresT := foldl_lower_stmt_all LeanStmtNoRawDivMod tb.toList htb (lower_expr_spec cond nt).1 #[] (by simp)
    have hresE := foldl_lower_stmt_all LeanStmtNoRawDivMod eb.toList heb resT.1 #[] (by simp)
    intro s hs
    simp only [Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · exact hc.1 s hs
    · unfold LeanStmtNoRawDivMod; exact ⟨hc.2, hresT, hresE⟩
  | .PSForRange var lo hi body =>
    have hlo := lower_expr_no_raw_divmod lo nt
    have hhi := lower_expr_no_raw_divmod hi (lower_expr_spec lo nt).1
    have hbd : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoRawDivMod s :=
      fun x hx k => lower_stmt_no_raw_divmod x k
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hl := forIn_id_foldl body ((lower_expr_spec hi (lower_expr_spec lo nt).1).1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl]
    have hresB := foldl_lower_stmt_all LeanStmtNoRawDivMod body.toList hbd
      (lower_expr_spec hi (lower_expr_spec lo nt).1).1 #[] (by simp)
    intro s hs
    simp only [Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | rfl
    · exact hlo.1 s hs
    · exact hhi.1 s hs
    · unfold LeanStmtNoRawDivMod; exact ⟨hlo.2, hhi.2, hresB⟩
  | .PSForElem var items body =>
    have hv := lower_expr_no_raw_divmod items nt
    have hbd : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList,
        LeanStmtNoRawDivMod s := fun x hx k => lower_stmt_no_raw_divmod x k
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl, Array.empty_append, mem_push_toList]
    intro s hs
    rcases hs with hs | rfl
    · exact hv.1 s hs
    · unfold LeanStmtNoRawDivMod
      exact ⟨hv.2, foldl_lower_stmt_all LeanStmtNoRawDivMod body.toList hbd
        (lower_expr_spec items nt).1 #[] (by simp)⟩
  | .PSMatch subject arms =>
    have hv := lower_expr_no_raw_divmod subject nt
    have hbd : ∀ a ∈ arms.toList, ∀ x ∈ a.2.toList, ∀ k,
        ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoRawDivMod s :=
      fun a ha x hx k => lower_stmt_no_raw_divmod x k
    rw [lowerStmtMatch_eq]
    simp only [mem_push_toList]
    intro s hs
    rcases hs with hs | rfl
    · exact hv.1 s hs
    · unfold LeanStmtNoRawDivMod
      exact ⟨hv.2, foldl_lower_arm_all LeanStmtNoRawDivMod arms.toList hbd
        ((lower_expr_spec subject nt).1, #[]) (by simp)⟩
  | .PSWhile cond measure body =>
    let r := lower_expr_spec cond nt
    have hc := lower_expr_no_raw_divmod cond nt
    have hm := lower_expr_no_raw_divmod measure r.1
    have hbd : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList,
        LeanStmtNoRawDivMod s := fun x hx k => lower_stmt_no_raw_divmod x k
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl, List.mem_singleton]
    intro s hs
    subst s
    unfold LeanStmtNoRawDivMod
    exact ⟨hc.2, hm.2, hc.1, hm.1, foldl_lower_stmt_all LeanStmtNoRawDivMod body.toList hbd
      (lower_expr_spec measure r.1).1 #[] (by simp)⟩
  | .PSReturn val =>
    have hv := lower_expr_no_raw_divmod val nt
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · exact hv.1 s hs
    · unfold LeanStmtNoRawDivMod; exact hv.2
  | .PSRaise _ =>
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, List.mem_singleton] at hs
    subst hs
    unfold LeanStmtNoRawDivMod; trivial
termination_by sizeOf st
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]

private theorem transpile_func_variants (f : PyFunc) :
    (transpile_func_spec f).variants.toList =
      f.variants.toList.map (fun v => (lower_expr_spec v 0).2) := by
  have hav : (transpile_func_spec f).variants =
      forIn (m := Id) f.variants #[] (fun v acc =>
        ForInStep.yield (acc.push (lower_expr_spec v 0).2)) := by
    unfold transpile_func_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    split <;> rfl
  rw [hav, forIn_id_foldl]
  simp

theorem transpile_func_no_raw_divmod (f : PyFunc) :
    LeanFuncNoRawDivMod (transpile_func_spec f) := by
  constructor
  · unfold transpile_func_spec lower_stmts_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hl := forIn_id_foldl f.body ((0 : Int), (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl]
    split <;> exact foldl_lower_stmt_all LeanStmtNoRawDivMod f.body.toList (fun st _ k => lower_stmt_no_raw_divmod st k) 0 #[] (by simp)
  · rw [transpile_func_variants]
    intro v hv
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨(lower_expr_no_raw_divmod e 0).2, (lower_expr_no_raw_divmod e 0).1⟩


/-- Theorem 1: `transpile_module_spec` NEVER emits raw `OpFloorDiv`/`OpMod` in any `LEBinOp`. -/
theorem transpile_module_no_raw_divmod (m : PyModule) :
    LeanModuleNoRawDivMod (transpile_module_spec m) := by
  unfold LeanModuleNoRawDivMod transpile_module_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  have hl := forIn_id_foldl m.funcs (#[] : Array LeanFunc) (fun f acc => acc.push (transpile_func_spec f))
  rw [hl]
  suffices ∀ (fs : List PyFunc) (acc : Array LeanFunc),
      (∀ lf ∈ acc.toList, LeanFuncNoRawDivMod lf) →
      ∀ lf ∈ (fs.foldl (fun a f => a.push (transpile_func_spec f)) acc).toList, LeanFuncNoRawDivMod lf by
    exact this m.funcs.toList #[] (by simp)
  intro fs
  induction fs with
  | nil => intro acc h; exact h
  | cons f t ih =>
    intro acc hacc
    apply ih
    intro lf hlf
    rw [mem_push_toList] at hlf
    rcases hlf with hlf | rfl
    · exact hacc lf hlf
    · exact transpile_func_no_raw_divmod f

private theorem transpile_module_logic (m : PyModule) :
    (transpile_module_spec m).logic.toList = m.logic.toList.map lower_logic_decl_spec := by
  unfold transpile_module_spec
  simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl]
  simp

/-- Type lowering keeps the shared formula tree and each ordered Horn clause. -/
theorem lower_logic_decl_preserves_formulas (decl : PyLogicDecl) :
    (lower_logic_decl_spec decl).body = decl.body ∧
    (lower_logic_decl_spec decl).rules.toList.map (fun r => (r.premises, r.conclusion)) =
      decl.rules.toList.map (fun r => (r.premises, r.conclusion)) := by
  constructor
  · unfold lower_logic_decl_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
  · unfold lower_logic_decl_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl]
    simp [lower_logic_rule_spec, Id.run, id_pure_eq, id_bind_eq]

private theorem logic_decl_uses_pycompat_eq (decl : PyLogicDecl) :
    logic_decl_uses_pycompat_spec decl = false ↔
      logic_uses_pycompat_spec decl.body = false ∧
      ∀ r ∈ decl.rules.toList, logic_uses_pycompat_spec r.conclusion = false ∧
        ∀ p ∈ r.premises.toList, logic_uses_pycompat_spec p = false := by
  unfold logic_decl_uses_pycompat_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  rw [forIn_id_foldl]
  simp only [forIn_bool_or]
  let combine (init : Bool) (rule : PyLogicRule) : Bool :=
    rule.premises.toList.foldl (fun c e => c || logic_uses_pycompat_spec e)
      (init || logic_uses_pycompat_spec rule.conclusion)
  change decl.rules.toList.foldl combine (logic_uses_pycompat_spec decl.body) = false ↔ _
  suffices ∀ (rules : List PyLogicRule) (b : Bool),
      rules.foldl combine b = false ↔ b = false ∧
        ∀ r ∈ rules, logic_uses_pycompat_spec r.conclusion = false ∧
          ∀ p ∈ r.premises.toList, logic_uses_pycompat_spec p = false by
    exact this _ _
  intro rules
  induction rules with
  | nil => simp
  | cons r rs ih =>
    intro b
    simp only [List.foldl_cons, ih, combine, foldl_or_eq_false, List.mem_cons,
      forall_eq_or_imp]
    simp [Bool.or_eq_false_iff, and_assoc]

/-- Every formula and rule in the lowered module retains the pure import boundary. -/
theorem transpile_module_logic_boundary_sound (m : PyModule)
    (hpure : module_uses_pycompat_spec m = false) :
    ∀ d ∈ (transpile_module_spec m).logic.toList,
      logic_uses_pycompat_spec d.body = false ∧
      ∀ r ∈ d.rules.toList, logic_uses_pycompat_spec r.conclusion = false ∧
        ∀ p ∈ r.premises.toList, logic_uses_pycompat_spec p = false := by
  conv at hpure => lhs; unfold module_uses_pycompat_spec
  simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false] at hpure
  intro d hd
  rw [transpile_module_logic] at hd
  obtain ⟨decl, hdecl, rfl⟩ := List.mem_map.mp hd
  have h := logic_decl_uses_pycompat_eq decl |>.mp (hpure.1.2 decl hdecl)
  obtain ⟨hBody, hRules⟩ := lower_logic_decl_preserves_formulas decl
  refine ⟨hBody ▸ h.1, ?_⟩
  intro rule hr
  have hmem : (rule.premises, rule.conclusion) ∈
      (lower_logic_decl_spec decl).rules.toList.map (fun r => (r.premises, r.conclusion)) :=
    List.mem_map.mpr ⟨rule, hr, rfl⟩
  rw [hRules] at hmem
  obtain ⟨source, hsource, heq⟩ := List.mem_map.mp hmem
  have hp := congrArg Prod.fst heq
  have hc := congrArg Prod.snd heq
  dsimp only at hp hc
  rw [← hc, ← hp]
  exact h.2 source hsource

/-! ## Theorem 2: Pure No-Lifting & `SpecCore`/`PyCompat` Import-Boundary Soundness -/

theorem expr_is_fallible_of_no_pycompat (e : PyExpr) (h : expr_uses_pycompat_spec e = false) :
    expr_is_fallible_spec e = false := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold expr_is_fallible_spec; rfl
  | .PEBinOp op l r =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    conv => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨h.1.1, expr_is_fallible_of_no_pycompat l h.1.2⟩, expr_is_fallible_of_no_pycompat r h.2⟩
  | .PEUnOp _ o | .PEAscribe o _ =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    conv => lhs; unfold expr_is_fallible_spec
    exact expr_is_fallible_of_no_pycompat o h
  | .PECmp _ l r =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    conv => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at h ⊢
    exact ⟨expr_is_fallible_of_no_pycompat l h.1, expr_is_fallible_of_no_pycompat r h.2⟩
  | .PEGet _ _ =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    cases h
  | .PESlice _ _ _ _ _ =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    cases h
  | .PELen a =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    conv => lhs; unfold expr_is_fallible_spec
    exact expr_is_fallible_of_no_pycompat a h
  | .PEList elems =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have h1 := forIn_bool_or elems expr_uses_pycompat_spec false
    rw [h1, foldl_or_eq_false] at h
    conv => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have h2 := forIn_bool_or elems expr_is_fallible_spec false
    rw [h2, foldl_or_eq_false]
    exact ⟨rfl, fun x hx => expr_is_fallible_of_no_pycompat x (h.2 x hx)⟩
  | .PECall _ args | .PEApply _ args =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have h1 := forIn_bool_or args expr_uses_pycompat_spec false
    rw [h1, foldl_or_eq_false] at h
    conv => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have h2 := forIn_bool_or args expr_is_fallible_spec false
    rw [h2, foldl_or_eq_false]
    exact ⟨rfl, fun x hx => expr_is_fallible_of_no_pycompat x (h.2 x hx)⟩
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

theorem stmt_is_fallible_of_no_pycompat (st : PyStmt) (h : stmt_uses_pycompat_spec st = false) :
    stmt_is_fallible_spec st = false := by
  match st with
  | .PSLet _ v | .PSAppend _ v | .PSReturn v =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    conv => lhs; unfold stmt_is_fallible_spec
    exact expr_is_fallible_of_no_pycompat v h
  | .PSSet _ _ _ | .PSRaise _ =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    cases h
  | .PSIf cond tb eb =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have ht1 := forIn_bool_or tb stmt_uses_pycompat_spec (expr_uses_pycompat_spec cond)
    rw [ht1] at h
    have he1 := forIn_bool_or eb stmt_uses_pycompat_spec
      (tb.toList.foldl (fun s x => s || stmt_uses_pycompat_spec x) (expr_uses_pycompat_spec cond))
    rw [he1, foldl_or_eq_false, foldl_or_eq_false] at h
    rcases h with ⟨⟨hc, htb⟩, heb⟩
    conv => lhs; unfold stmt_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have ht2 := forIn_bool_or tb stmt_is_fallible_spec (expr_is_fallible_spec cond)
    rw [ht2]
    have he2 := forIn_bool_or eb stmt_is_fallible_spec
      (tb.toList.foldl (fun s x => s || stmt_is_fallible_spec x) (expr_is_fallible_spec cond))
    rw [he2, foldl_or_eq_false, foldl_or_eq_false]
    exact ⟨⟨expr_is_fallible_of_no_pycompat cond hc, fun x hx => stmt_is_fallible_of_no_pycompat x (htb x hx)⟩,
      fun x hx => stmt_is_fallible_of_no_pycompat x (heb x hx)⟩
  | .PSForRange _ lo hi body =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have hb1 := forIn_bool_or body stmt_uses_pycompat_spec (expr_uses_pycompat_spec lo || expr_uses_pycompat_spec hi)
    rw [hb1, foldl_or_eq_false, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨hlo, hhi⟩, hbd⟩
    conv => lhs; unfold stmt_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hb2 := forIn_bool_or body stmt_is_fallible_spec (expr_is_fallible_spec lo || expr_is_fallible_spec hi)
    rw [hb2, foldl_or_eq_false, Bool.or_eq_false_iff]
    exact ⟨⟨expr_is_fallible_of_no_pycompat lo hlo, expr_is_fallible_of_no_pycompat hi hhi⟩,
      fun x hx => stmt_is_fallible_of_no_pycompat x (hbd x hx)⟩
  | .PSForElem _ items body =>
    unfold stmt_uses_pycompat_spec at h
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false] at h
    unfold stmt_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false]
    exact ⟨expr_is_fallible_of_no_pycompat items h.1,
      fun x hx => stmt_is_fallible_of_no_pycompat x (h.2 x hx)⟩
  | .PSMatch subject arms =>
    rw [stmtUsesPyCompat_match_eq, foldl_arm_or_eq_false] at h
    rw [stmtIsFallible_match_eq, foldl_arm_or_eq_false]
    exact ⟨expr_is_fallible_of_no_pycompat subject h.1,
      fun a ha x hx => stmt_is_fallible_of_no_pycompat x (h.2 a ha x hx)⟩
  | .PSWhile lo hi body =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have hb1 := forIn_bool_or body stmt_uses_pycompat_spec (expr_uses_pycompat_spec lo || expr_uses_pycompat_spec hi)
    rw [hb1, foldl_or_eq_false, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨hlo, hhi⟩, hbd⟩
    conv => lhs; unfold stmt_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hb2 := forIn_bool_or body stmt_is_fallible_spec (expr_is_fallible_spec lo || expr_is_fallible_spec hi)
    rw [hb2, foldl_or_eq_false, Bool.or_eq_false_iff]
    exact ⟨⟨expr_is_fallible_of_no_pycompat lo hlo, expr_is_fallible_of_no_pycompat hi hhi⟩,
      fun x hx => stmt_is_fallible_of_no_pycompat x (hbd x hx)⟩
termination_by sizeOf st
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]

theorem lower_type_no_except (t : PyType) : LeanTypeNoExcept (lower_type_spec t) := by
  induction t with
  | PTInt | PTBool | PTStr | PTUnit | PTProp | PTNamed _ =>
    unfold lower_type_spec; simp [Id.run, id_pure_eq, LeanTypeNoExcept]
  | PTList elem ih | PTOption elem ih =>
    unfold lower_type_spec; simpa [Id.run, id_pure_eq, id_bind_eq, LeanTypeNoExcept] using ih

  | PTPair l r ihl ihr =>
    simp [lower_type_spec, Id.run, id_pure_eq, LeanTypeNoExcept, ihl, ihr]

/-- Pure expressions (no fallible ops) emit zero lifted monadic binds and consume zero temps. -/
theorem lower_expr_pure_no_lifting (e : PyExpr) (nt : Int)
    (hpure : expr_is_fallible_spec e = false) :
    (lower_expr_spec e nt).1 = nt ∧ (lower_expr_spec e nt).2.1 = #[] := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold lower_expr_spec; simp [Id.run, id_pure_eq]
  | .PEBinOp op l r =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at hpure
    rcases hpure with ⟨⟨hop, hl⟩, hr⟩
    have ihl := lower_expr_pure_no_lifting l nt hl
    have ihr := lower_expr_pure_no_lifting r (lower_expr_spec l nt).1 hr
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases op with
    | OpFloorDiv | OpMod => unfold binop_is_fallible_spec at hop; cases hop
    | OpAdd | OpSub | OpMul | OpAnd | OpOr =>
      rw [ihl.1] at ihr
      simp [lower_bool_binop_spec, Id.run, id_pure_eq, ihl.1, ihl.2, ihr.1, ihr.2]
  | .PEUnOp _ o | .PEAscribe o _ =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    have iho := lower_expr_pure_no_lifting o nt hpure
    unfold lower_expr_spec; simpa [Id.run, id_pure_eq, id_bind_eq] using iho
  | .PECmp _ l r =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at hpure
    have ihl := lower_expr_pure_no_lifting l nt hpure.1
    have ihr := lower_expr_pure_no_lifting r (lower_expr_spec l nt).1 hpure.2
    rw [ihl.1] at ihr
    unfold lower_expr_spec; simp [Id.run, id_pure_eq, ihl.1, ihl.2, ihr.1, ihr.2]
  | .PEGet _ _ =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    cases hpure
  | .PESlice a has_lo lo has_hi hi =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq] at hpure
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases has_lo <;> cases has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hpure ⊢
    · have iha := lower_expr_pure_no_lifting a nt hpure
      simp [iha.1, iha.2]
    · have iha := lower_expr_pure_no_lifting a nt hpure.1
      have ihh := lower_expr_pure_no_lifting hi (lower_expr_spec a nt).1 hpure.2
      rw [iha.1] at ihh
      simp [iha.1, iha.2, ihh.1, ihh.2]
    · have iha := lower_expr_pure_no_lifting a nt hpure.1
      have ihl := lower_expr_pure_no_lifting lo (lower_expr_spec a nt).1 hpure.2
      rw [iha.1] at ihl
      simp [iha.1, iha.2, ihl.1, ihl.2]
    · have iha := lower_expr_pure_no_lifting a nt hpure.1.1
      have ihl := lower_expr_pure_no_lifting lo (lower_expr_spec a nt).1 hpure.1.2
      have ihh := lower_expr_pure_no_lifting hi (lower_expr_spec lo (lower_expr_spec a nt).1).1 hpure.2
      rw [iha.1] at ihl ihh
      rw [ihl.1] at ihh
      simp [iha.1, iha.2, ihl.1, ihl.2, ihh.1, ihh.2]
  | .PELen a =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    have iha := lower_expr_pure_no_lifting a nt hpure
    unfold lower_expr_spec; simpa [Id.run, id_pure_eq, id_bind_eq] using iha
  | .PEList elems =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at hpure
    have hb := forIn_bool_or elems expr_is_fallible_spec false
    rw [hb, foldl_or_eq_false] at hpure
    have hxs : ∀ x ∈ elems.toList, ∀ k, (lower_expr_spec x k).1 = k ∧ (lower_expr_spec x k).2.1 = #[] :=
      fun x hx k => lower_expr_pure_no_lifting x k (hpure.2 x hx)
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl elems (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    suffices ∀ (l : List PyExpr) (es : Array LeanExpr),
        (∀ x ∈ l, ∀ k, (lower_expr_spec x k).1 = k ∧ (lower_expr_spec x k).2.1 = #[]) →
        let r := l.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt, #[], es)
        r.1 = nt ∧ r.2.1 = #[] by
      exact this elems.toList #[] hxs
    intro l
    induction l with
    | nil => intro es _; exact ⟨rfl, rfl⟩
    | cons a t ih =>
      intro es hall
      have ha := hall a (List.mem_cons_self ..) nt
      simp only [List.foldl_cons, ha.1, ha.2, Array.append_empty]
      exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  | .PECall _ args | .PEApply _ args =>
    conv at hpure => lhs; unfold expr_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at hpure
    have hb := forIn_bool_or args expr_is_fallible_spec false
    rw [hb, foldl_or_eq_false] at hpure
    have hxs : ∀ x ∈ args.toList, ∀ k, (lower_expr_spec x k).1 = k ∧ (lower_expr_spec x k).2.1 = #[] :=
      fun x hx k => lower_expr_pure_no_lifting x k (hpure.2 x hx)
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    suffices ∀ (l : List PyExpr) (es : Array LeanExpr),
        (∀ x ∈ l, ∀ k, (lower_expr_spec x k).1 = k ∧ (lower_expr_spec x k).2.1 = #[]) →
        let r := l.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt, #[], es)
        r.1 = nt ∧ r.2.1 = #[] by
      exact this args.toList #[] hxs
    intro l
    induction l with
    | nil => intro es _; exact ⟨rfl, rfl⟩
    | cons a t ih =>
      intro es hall
      have ha := hall a (List.mem_cons_self ..) nt
      simp only [List.foldl_cons, ha.1, ha.2, Array.append_empty]
      exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

theorem lower_expr_no_pycompat (e : PyExpr) (nt : Int)
    (h : expr_uses_pycompat_spec e = false) :
    (lower_expr_spec e nt).2.1 = #[] ∧ LeanExprNoPyCompat (lower_expr_spec e nt).2.2 := by
  have hlift := lower_expr_pure_no_lifting e nt (expr_is_fallible_of_no_pycompat e h)
  refine ⟨hlift.2, ?_⟩
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold lower_expr_spec; simp [Id.run, id_pure_eq, LeanExprNoPyCompat]
  | .PEBinOp op l r =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at h
    have ihl := lower_expr_no_pycompat l nt h.1.2
    have ihr := lower_expr_no_pycompat r (lower_expr_spec l nt).1 h.2
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases op with
    | OpFloorDiv | OpMod => unfold binop_is_fallible_spec at h; simp at h
    | OpAdd | OpSub | OpMul | OpAnd | OpOr =>
      simp [lower_bool_binop_spec, Id.run, id_pure_eq, ihr.1, LeanExprNoPyCompat, ihl.2, ihr.2]
  | .PEUnOp _ o =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    have iho := lower_expr_no_pycompat o nt h
    unfold lower_expr_spec; simpa [Id.run, id_pure_eq, id_bind_eq, LeanExprNoPyCompat] using iho.2
  | .PEAscribe value ty =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    have ih := lower_expr_no_pycompat value nt h
    unfold lower_expr_spec
    simp [Id.run, id_pure_eq, LeanExprNoPyCompat, ih.2, lower_type_no_except ty]
  | .PECmp _ l r =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at h
    have ihl := lower_expr_no_pycompat l nt h.1
    have ihr := lower_expr_no_pycompat r (lower_expr_spec l nt).1 h.2
    unfold lower_expr_spec; unfold LeanExprNoPyCompat; exact ⟨ihl.2, ihr.2⟩
  | .PEGet _ _ | .PESlice _ _ _ _ _ =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    cases h
  | .PELen a =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    have iha := lower_expr_no_pycompat a nt h
    unfold lower_expr_spec; simpa [Id.run, id_pure_eq, id_bind_eq, LeanExprNoPyCompat] using iha.2
  | .PEList elems =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have hb := forIn_bool_or elems expr_uses_pycompat_spec false
    rw [hb, foldl_or_eq_false] at h
    have hxs : ∀ x ∈ elems.toList, ∀ k, LeanExprNoPyCompat (lower_expr_spec x k).2.2 :=
      fun x hx k => (lower_expr_no_pycompat x k (h.2 x hx)).2
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl elems (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    unfold LeanExprNoPyCompat
    suffices ∀ (l : List PyExpr) (k0 : Int) (st0 : Array LeanStmt) (es0 : Array LeanExpr),
        (∀ x ∈ l, ∀ k, LeanExprNoPyCompat (lower_expr_spec x k).2.2) →
        (∀ y ∈ es0.toList, LeanExprNoPyCompat y) →
        ∀ y ∈ (l.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (k0, st0, es0)).2.2.toList,
          LeanExprNoPyCompat y by
      exact this elems.toList nt #[] #[] hxs (by simp)
    intro l
    induction l with
    | nil => intro _ _ _ _ hes; exact hes
    | cons a t ih =>
      intro k0 st0 es0 hall hes
      apply ih _ _ _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      intro y hy
      rw [mem_push_toList] at hy
      rcases hy with hy | rfl
      · exact hes y hy
      · exact hall a (List.mem_cons_self ..) k0
  | .PECall _ args | .PEApply _ args =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have hb := forIn_bool_or args expr_uses_pycompat_spec false
    rw [hb, foldl_or_eq_false] at h
    have hxs : ∀ x ∈ args.toList, ∀ k, LeanExprNoPyCompat (lower_expr_spec x k).2.2 :=
      fun x hx k => (lower_expr_no_pycompat x k (h.2 x hx)).2
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    unfold LeanExprNoPyCompat
    suffices ∀ (l : List PyExpr) (k0 : Int) (st0 : Array LeanStmt) (es0 : Array LeanExpr),
        (∀ x ∈ l, ∀ k, LeanExprNoPyCompat (lower_expr_spec x k).2.2) →
        (∀ y ∈ es0.toList, LeanExprNoPyCompat y) →
        ∀ y ∈ (l.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (k0, st0, es0)).2.2.toList,
          LeanExprNoPyCompat y by
      exact this args.toList nt #[] #[] hxs (by simp)
    intro l
    induction l with
    | nil => intro _ _ _ _ hes; exact hes
    | cons a t ih =>
      intro k0 st0 es0 hall hes
      apply ih _ _ _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      intro y hy
      rw [mem_push_toList] at hy
      rcases hy with hy | rfl
      · exact hes y hy
      · exact hall a (List.mem_cons_self ..) k0
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

theorem lower_stmt_no_pycompat (st : PyStmt) (nt : Int)
    (h : stmt_uses_pycompat_spec st = false) :
    ∀ s ∈ (lower_stmt_spec st nt).2.toList, LeanStmtNoPyCompat s := by
  match st with
  | .PSLet name val =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    have hv := lower_expr_no_pycompat val nt h
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, hv.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact hv.2
  | .PSSet _ _ _ | .PSRaise _ =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    cases h
  | .PSAppend arr val =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    have hv := lower_expr_no_pycompat val nt h
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, hv.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact hv.2
  | .PSIf cond tb eb =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have ht1 := forIn_bool_or tb stmt_uses_pycompat_spec (expr_uses_pycompat_spec cond)
    rw [ht1] at h
    have he1 := forIn_bool_or eb stmt_uses_pycompat_spec
      (tb.toList.foldl (fun s x => s || stmt_uses_pycompat_spec x) (expr_uses_pycompat_spec cond))
    rw [he1, foldl_or_eq_false, foldl_or_eq_false] at h
    rcases h with ⟨⟨hc, htb⟩, heb⟩
    have hce := lower_expr_no_pycompat cond nt hc
    have htb' : ∀ x ∈ tb.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoPyCompat s :=
      fun x hx k => lower_stmt_no_pycompat x k (htb x hx)
    have heb' : ∀ x ∈ eb.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoPyCompat s :=
      fun x hx k => lower_stmt_no_pycompat x k (heb x hx)
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hl1 := forIn_id_foldl tb ((lower_expr_spec cond nt).1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl1]
    let resT := tb.toList.foldl (fun (acc : Int × Array LeanStmt) x =>
      let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2)) ((lower_expr_spec cond nt).1, #[])
    have hl2 := forIn_id_foldl eb (resT.1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl2]
    have hresT := foldl_lower_stmt_all LeanStmtNoPyCompat tb.toList htb' (lower_expr_spec cond nt).1 #[] (by simp)
    have hresE := foldl_lower_stmt_all LeanStmtNoPyCompat eb.toList heb' resT.1 #[] (by simp)
    intro s hs
    simp only [hce.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact ⟨hce.2, hresT, hresE⟩
  | .PSForRange var lo hi body =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at h
    have hb1 := forIn_bool_or body stmt_uses_pycompat_spec (expr_uses_pycompat_spec lo || expr_uses_pycompat_spec hi)
    rw [hb1, foldl_or_eq_false, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨hlo, hhi⟩, hbd⟩
    have hlo' := lower_expr_no_pycompat lo nt hlo
    have hhi' := lower_expr_no_pycompat hi (lower_expr_spec lo nt).1 hhi
    have hbd' : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoPyCompat s :=
      fun x hx k => lower_stmt_no_pycompat x k (hbd x hx)
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hl := forIn_id_foldl body ((lower_expr_spec hi (lower_expr_spec lo nt).1).1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl]
    have hresB := foldl_lower_stmt_all LeanStmtNoPyCompat body.toList hbd'
      (lower_expr_spec hi (lower_expr_spec lo nt).1).1 #[] (by simp)
    intro s hs
    simp only [hlo'.1, hhi'.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact ⟨hlo'.2, hhi'.2, hresB⟩
  | .PSForElem var items body =>
    unfold stmt_uses_pycompat_spec at h
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false] at h
    have hv := lower_expr_no_pycompat items nt h.1
    have hbd : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList,
        LeanStmtNoPyCompat s := fun x hx k => lower_stmt_no_pycompat x k (h.2 x hx)
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl, Array.empty_append, mem_push_toList]
    intro s hs
    rcases hs with hs | rfl
    · rw [hv.1] at hs
      simp at hs
    · unfold LeanStmtNoPyCompat
      exact ⟨hv.2, foldl_lower_stmt_all LeanStmtNoPyCompat body.toList hbd
        (lower_expr_spec items nt).1 #[] (by simp)⟩
  | .PSMatch subject arms =>
    rw [stmtUsesPyCompat_match_eq, foldl_arm_or_eq_false] at h
    have hv := lower_expr_no_pycompat subject nt h.1
    have hbd : ∀ a ∈ arms.toList, ∀ x ∈ a.2.toList, ∀ k,
        ∀ s ∈ (lower_stmt_spec x k).2.toList, LeanStmtNoPyCompat s :=
      fun a ha x hx k => lower_stmt_no_pycompat x k (h.2 a ha x hx)
    rw [lowerStmtMatch_eq]
    simp only [mem_push_toList]
    intro s hs
    rcases hs with hs | rfl
    · rw [hv.1] at hs
      simp at hs
    · unfold LeanStmtNoPyCompat
      exact ⟨hv.2, foldl_lower_arm_all LeanStmtNoPyCompat arms.toList hbd
        ((lower_expr_spec subject nt).1, #[]) (by simp)⟩
  | .PSWhile cond measure body =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false,
      Bool.or_eq_false_iff] at h
    let r := lower_expr_spec cond nt
    have hc := lower_expr_no_pycompat cond nt h.1.1
    have hm := lower_expr_no_pycompat measure r.1 h.1.2
    have hbd : ∀ x ∈ body.toList, ∀ k, ∀ s ∈ (lower_stmt_spec x k).2.toList,
        LeanStmtNoPyCompat s := fun x hx k => lower_stmt_no_pycompat x k (h.2 x hx)
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl, List.mem_singleton]
    intro s hs
    subst s
    unfold LeanStmtNoPyCompat
    refine ⟨hc.2, hm.2, ?_, ?_, foldl_lower_stmt_all LeanStmtNoPyCompat body.toList hbd
      (lower_expr_spec measure r.1).1 #[] (by simp)⟩
    · simp [hc.1]
    · simp only [r, hm.1, Array.toList_empty, List.not_mem_nil, false_implies, implies_true]
  | .PSReturn val =>
    conv at h => lhs; unfold stmt_uses_pycompat_spec
    have hv := lower_expr_no_pycompat val nt h
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, hv.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact hv.2
termination_by sizeOf st
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]

theorem transpile_func_boundary_sound (f : PyFunc) (h : func_uses_pycompat_spec f = false) :
    LeanFuncNoPyCompat (transpile_func_spec f) := by
  conv at h => lhs; unfold func_uses_pycompat_spec
  simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false] at h
  have hfall : func_is_fallible_spec f = false := by
    conv => lhs; unfold func_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false]
    exact ⟨⟨trivial, fun v hv => expr_is_fallible_of_no_pycompat v (h.1.2 v hv)⟩,
      fun s hs => stmt_is_fallible_of_no_pycompat s (h.2 s hs)⟩
  have hbody : (transpile_func_spec f).is_fallible = false ∧
      LeanTypeNoExcept (transpile_func_spec f).ret_ty ∧
      ∀ s ∈ (transpile_func_spec f).body.toList, LeanStmtNoPyCompat s := by
    unfold transpile_func_spec lower_stmts_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    rw [hfall]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl := forIn_id_foldl f.body ((0 : Int), (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
    rw [hl]
    refine ⟨trivial, lower_type_no_except f.ret_ty, ?_⟩
    exact foldl_lower_stmt_all LeanStmtNoPyCompat f.body.toList
      (fun st hst k => lower_stmt_no_pycompat st k (h.2 st hst)) 0 #[] (by simp)
  refine ⟨hbody.1, hbody.2.1, hbody.2.2, ?_⟩
  rw [transpile_func_variants]
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  exact lower_expr_no_pycompat e 0 (h.1.2 e he)


/-- Theorem 2: Pure `PyModule`s never set `imports_pycompat` nor emit any `PyCompat` constructs. -/
theorem transpile_module_boundary_sound (m : PyModule)
    (hpure : module_uses_pycompat_spec m = false) :
    (transpile_module_spec m).imports_pycompat = false ∧
    ∀ f ∈ (transpile_module_spec m).funcs.toList, LeanFuncNoPyCompat f := by
  have hfuncs : ∀ f ∈ m.funcs.toList, func_uses_pycompat_spec f = false := by
    conv at hpure => lhs; unfold module_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_bool_or, foldl_or_eq_false] at hpure
    exact hpure.2
  unfold transpile_module_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  refine ⟨hpure, ?_⟩
  have hl := forIn_id_foldl m.funcs (#[] : Array LeanFunc) (fun f acc => acc.push (transpile_func_spec f))
  rw [hl]
  suffices ∀ (fs : List PyFunc) (acc : Array LeanFunc),
      (∀ f ∈ fs, func_uses_pycompat_spec f = false) →
      (∀ lf ∈ acc.toList, LeanFuncNoPyCompat lf) →
      ∀ lf ∈ (fs.foldl (fun a f => a.push (transpile_func_spec f)) acc).toList, LeanFuncNoPyCompat lf by
    exact this m.funcs.toList #[] hfuncs (by simp)
  intro fs
  induction fs with
  | nil => intro acc _ h; exact h
  | cons f t ih =>
    intro acc hfs hacc
    apply ih _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    intro lf hlf
    rw [mem_push_toList] at hlf
    rcases hlf with hlf | rfl
    · exact hacc lf hlf
    · exact transpile_func_boundary_sound f (hfs f (List.mem_cons_self ..))

/-! ## Big-Step Semantics & Theorem 3: Semantic Preservation -/

/-- Dynamic value domain shared by `PyExpr` and `LeanExpr` big-step semantics. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (s : String)
  | vNone
  | vArray (elems : Array Val)
  | vTuple (elems : Array Val)
  | vRecord (ctor : String) (fields : Array Val)
  | vSome (value : Val)
  | vUnit
  deriving Repr, BEq

def evalPrimitive (op : PurePrimitive) (args : Array Val) : Val :=
  match op, args.toList with
  | .PrimTuple, _ => .vTuple args
  | .PrimTupleGet i _, [.vTuple elems] => (elems[i.toNat]?).getD .vNone
  | .PrimCtor ctor order, _ => .vRecord ctor (order.map fun i => (args[i.toNat]?).getD .vNone)
  | .PrimField _ i, [.vRecord _ fields] => (fields[i.toNat]?).getD .vNone
  | .PrimConcat, [.vArray a, .vArray b] => .vArray (a ++ b)
  | .PrimConcat, [.vStr a, .vStr b] => .vStr (a ++ b)
  | .PrimStrInt, [.vInt n] => .vStr (toString n)
  | .PrimStrBool, [.vBool b] => .vStr (if b then "True" else "False")
  | .PrimSome, [v] => .vSome v
  | .PrimLiteralIndex i, [.vArray xs] => (xs[i.toNat]?).getD .vNone
  | .PrimToNat, [.vInt n] => .vInt (n.toNat : Int)
  | .PrimOptionToInt, [v] => v
  | .PrimDecide, [.vBool b] => .vBool b
  | .PrimProvenIndex, [.vArray xs, .vInt idx] => (xs[idx.toNat]?).getD .vNone
  | .PrimUnit, [] => .vUnit
  | _, _ => .vNone

abbrev Env := String → Option Val
abbrev FnEnv := String → Array Val → Val

def Env.set (env : Env) (x : String) (v : Val) : Env :=
  fun y => if y == x then some v else env y

def evalPureBinOp : PyBinOp → Val → Val → Val
  | .OpAdd, .vInt a, .vInt b => .vInt (a + b)
  | .OpAdd, .vStr a, .vStr b => .vStr (a ++ b)
  | .OpSub, .vInt a, .vInt b => .vInt (a - b)
  | .OpMul, .vInt a, .vInt b => .vInt (a * b)
  | .OpAnd, .vBool false, _ => .vBool false
  | .OpAnd, .vBool true, .vBool b => .vBool b
  | .OpOr, .vBool true, _ => .vBool true
  | .OpOr, .vBool false, .vBool b => .vBool b
  | _, _, _ => .vNone

private def matchesBool : Val → Bool → Bool
  | .vBool b, expected => b == expected
  | _, _ => false

private def shortCircuit : PyBinOp → Val → Bool
  | .OpAnd, v => matchesBool v false
  | .OpOr, v => matchesBool v true
  | _, _ => false

private def boolOperator (skipValue : Bool) : PyBinOp :=
  if skipValue then .OpOr else .OpAnd

private theorem shortCircuit_boolOperator (skipValue : Bool) (v : Val) :
    shortCircuit (boolOperator skipValue) v = matchesBool v skipValue := by
  cases skipValue <;> rfl

private theorem evalPureBinOp_skipped (skipValue : Bool) (v w : Val) :
    evalPureBinOp (boolOperator skipValue) v w = v ∨
      matchesBool v skipValue = false := by
  cases v with
  | vBool x => cases x <;> cases skipValue <;> first | exact Or.inl rfl | exact Or.inr rfl
  | vInt _ | vStr _ | vNone | vArray _ | vTuple _ | vRecord _ _ | vSome _ | vUnit => exact Or.inr rfl

def evalPyBinOp : PyBinOp → Val → Val → Except PyError Val
  | .OpFloorDiv, .vInt a, .vInt b => do let q ← pyDiv a b; return .vInt q
  | .OpMod, .vInt a, .vInt b => do let r ← pyMod a b; return .vInt r
  | op, v1, v2 => .ok (evalPureBinOp op v1 v2)

private theorem evalPyBinOp_boolOperator (skipValue : Bool) (v w : Val) :
    evalPyBinOp (boolOperator skipValue) v w =
      .ok (evalPureBinOp (boolOperator skipValue) v w) := by
  cases skipValue <;> rfl

def evalUnOp : PyUnOp → Val → Val
  | .UnNeg, .vInt a => .vInt (-a)
  | .UnNot, .vBool b => .vBool (!b)
  | _, _ => .vNone

def evalCmpOp : PyCmpOp → Val → Val → Val
  | .CmpEq, v1, v2 => .vBool (v1 == v2)
  | .CmpNe, v1, v2 => .vBool (v1 != v2)
  | .CmpLt, .vInt a, .vInt b => .vBool (decide (a < b))
  | .CmpLe, .vInt a, .vInt b => .vBool (decide (a ≤ b))
  | .CmpGt, .vInt a, .vInt b => .vBool (decide (a > b))
  | .CmpGe, .vInt a, .vInt b => .vBool (decide (a ≥ b))
  | _, _, _ => .vBool false

def evalGetVal : Val → Val → Except PyError Val
  | .vArray xs, .vInt idx => pyGet xs idx
  | _, _ => .error PyError.valueError

def evalSliceVal (arr : Val) (lo hi : Option Val) : Val :=
  match arr with
  | .vArray xs =>
    match lo, hi with
    | none, none => .vArray (pySlice xs none none)
    | some (.vInt l), none => .vArray (pySlice xs (some l) none)
    | none, some (.vInt h) => .vArray (pySlice xs none (some h))
    | some (.vInt l), some (.vInt h) => .vArray (pySlice xs (some l) (some h))
    | _, _ => .vNone
  | _ => .vNone

def evalLenVal : Val → Val
  | .vArray xs => .vInt (xs.size : Int)
  | _ => .vInt 0

mutual
/-- Big-step evaluator for `PyExpr` using `PyCompat` (`pyDiv`, `pyMod`, `pyGet`, `pySlice`). -/
def evalPyExpr (fnEnv : FnEnv) (env : Env) (e : PyExpr) : Except PyError Val :=
  match e with
  | .PEInt n => .ok (.vInt n)
  | .PEBool b => .ok (.vBool b)
  | .PEStr s => .ok (.vStr s)
  | .PENone => .ok .vNone
  | .PEVar x => .ok ((env x).getD .vNone)
  | .PEBinOp op l r => do
    let v1 ← evalPyExpr fnEnv env l
    if shortCircuit op v1 then
      return v1
    else
      let v2 ← evalPyExpr fnEnv env r
      evalPyBinOp op v1 v2
  | .PEUnOp op o => do
    let v ← evalPyExpr fnEnv env o
    return evalUnOp op v
  | .PEAscribe value _ => evalPyExpr fnEnv env value
  | .PECmp op l r => do
    let v1 ← evalPyExpr fnEnv env l
    let v2 ← evalPyExpr fnEnv env r
    return evalCmpOp op v1 v2
  | .PEGet a i => do
    let va ← evalPyExpr fnEnv env a
    let vi ← evalPyExpr fnEnv env i
    evalGetVal va vi
  | .PESlice a has_lo lo has_hi hi => do
    let va ← evalPyExpr fnEnv env a
    let vlo ← if has_lo then do let v ← evalPyExpr fnEnv env lo; pure (some v) else pure none
    let vhi ← if has_hi then do let v ← evalPyExpr fnEnv env hi; pure (some v) else pure none
    return evalSliceVal va vlo vhi
  | .PELen a => do
    let va ← evalPyExpr fnEnv env a
    return evalLenVal va
  | .PEList elems => do
    let vs ← evalPyList fnEnv env elems.toList #[]
    return .vArray vs
  | .PECall fn args => do
    let vs ← evalPyList fnEnv env args.toList #[]
    return fnEnv fn vs
  | .PEApply op args => do
    let vs ← evalPyList fnEnv env args.toList #[]
    return evalPrimitive op vs
termination_by sizeOf e
decreasing_by
  all_goals
    try (have h2 : sizeOf elems.toList < sizeOf elems := by cases elems; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf args.toList < sizeOf args := by cases args; simp +arith
         simp +arith; omega)
    try (simp +arith)

def evalPyList (fnEnv : FnEnv) (env : Env) (xs : List PyExpr) (acc : Array Val) :
    Except PyError (Array Val) :=
  match xs with
  | [] => .ok acc
  | x :: rest => do
    let v ← evalPyExpr fnEnv env x
    evalPyList fnEnv env rest (acc.push v)
termination_by sizeOf xs
end

mutual
/-- Total pure evaluator for lowered `LeanExpr`s (all fallible ops were lifted to `LSBind`). -/
def evalLeanExpr (fnEnv : FnEnv) (env : Env) (e : LeanExpr) : Val :=
  match e with
  | .LEInt n => .vInt n
  | .LEBool b => .vBool b
  | .LEStr s => .vStr s
  | .LENone => .vNone
  | .LEVar x => (env x).getD .vNone
  | .LEBinOp op l r => evalPureBinOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r)
  | .LEUnOp op o => evalUnOp op (evalLeanExpr fnEnv env o)
  | .LEAscribe value _ => evalLeanExpr fnEnv env value
  | .LECmp op l r => evalCmpOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r)
  | .LEPySlice a has_lo lo has_hi hi =>
    let va := evalLeanExpr fnEnv env a
    let vlo := if has_lo then some (evalLeanExpr fnEnv env lo) else none
    let vhi := if has_hi then some (evalLeanExpr fnEnv env hi) else none
    evalSliceVal va vlo vhi
  | .LESizeInt a => evalLenVal (evalLeanExpr fnEnv env a)
  | .LEArray elems => .vArray (evalLeanList fnEnv env elems.toList #[])
  | .LECall fn args => fnEnv fn (evalLeanList fnEnv env args.toList #[])
  | .LEApply op args => evalPrimitive op (evalLeanList fnEnv env args.toList #[])
termination_by sizeOf e
decreasing_by
  all_goals
    try (have h2 : sizeOf elems.toList < sizeOf elems := by cases elems; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf args.toList < sizeOf args := by cases args; simp +arith
         simp +arith; omega)
    try (simp +arith)

def evalLeanList (fnEnv : FnEnv) (env : Env) (xs : List LeanExpr) (acc : Array Val) : Array Val :=
  match xs with
  | [] => acc
  | x :: rest => evalLeanList fnEnv env rest (acc.push (evalLeanExpr fnEnv env x))
termination_by sizeOf xs
end

/-- Execute a single lifted `LeanMonadicOp` (`pyDiv`, `pyMod`, `pyGet`). -/
def execMonadicOp (fnEnv : FnEnv) (env : Env) : LeanMonadicOp → Except PyError Val
  | .MOPyDiv l r =>
    match evalLeanExpr fnEnv env l, evalLeanExpr fnEnv env r with
    | .vInt a, .vInt b => do let q ← pyDiv a b; return .vInt q
    | _, _ => .ok .vNone
  | .MOPyMod l r =>
    match evalLeanExpr fnEnv env l, evalLeanExpr fnEnv env r with
    | .vInt a, .vInt b => do let r' ← pyMod a b; return .vInt r'
    | _, _ => .ok .vNone
  | .MOPyGet a i => evalGetVal (evalLeanExpr fnEnv env a) (evalLeanExpr fnEnv env i)
  | .MOPySet _ _ _ => .error PyError.valueError

/-- Execute lifted binds, evaluating conditional right operands only when needed. -/
def execBindStmts (fnEnv : FnEnv) (env : Env) (ss : List LeanStmt) : Except PyError Env :=
  match ss with
  | [] => .ok env
  | .LSBind target op :: rest => do
    let v ← execMonadicOp fnEnv env op
    execBindStmts fnEnv (Env.set env target v) rest
  | .LSBool target skipValue left rhs right :: rest => do
    let vl := evalLeanExpr fnEnv env left
    if matchesBool vl skipValue then
      execBindStmts fnEnv (Env.set env target vl) rest
    else
      let env' ← execBindStmts fnEnv env rhs.toList
      let vr := evalLeanExpr fnEnv env' right
      execBindStmts fnEnv (Env.set env' target (evalPureBinOp (boolOperator skipValue) vl vr)) rest
  | _ :: _ => .error PyError.valueError
termination_by sizeOf ss
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have : sizeOf rhs.toList < sizeOf rhs := by cases rhs; simp +arith
       simp +arith; omega)

private theorem execBindStmts_append (fnEnv : FnEnv) (env : Env) (s1 s2 : List LeanStmt) :
    execBindStmts fnEnv env (s1 ++ s2) = (do
      let env1 ← execBindStmts fnEnv env s1
      execBindStmts fnEnv env1 s2) := by
  induction s1 generalizing env with
  | nil => simp [execBindStmts, bind, Except.bind]
  | cons s t ih =>
    cases s with
    | LSBind target op =>
      simp only [List.cons_append, execBindStmts, bind, Except.bind]
      cases execMonadicOp fnEnv env op with
      | error e => rfl
      | ok v => exact ih (Env.set env target v)
    | LSBool target skipValue left rhs right =>
      simp only [List.cons_append, execBindStmts, bind, Except.bind]
      split
      · exact ih _
      · cases execBindStmts fnEnv env rhs.toList with
        | error _ => rfl
        | ok _ => exact ih _
    | LSAssign _ _ | LSPush _ _ | LSIf _ _ _ | LSForRange _ _ _ _ | LSForElem _ _ _ | LSMatch _ _ | LSWhile _ _ _ _ _ | LSReturn _ | LSThrow _ =>
      simp [execBindStmts, bind, Except.bind]

/-! ## Hygiene predicates & environment frame lemmas -/

/-- Source expression `e` references no compiler-reserved temp name `_t<k>` with `k ≥ nt`. -/
def PyExprNoTmpFrom (nt : Int) : PyExpr → Prop
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone => True
  | .PEVar x => ∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k
  | .PEBinOp _ l r => PyExprNoTmpFrom nt l ∧ PyExprNoTmpFrom nt r
  | .PEUnOp _ o | .PEAscribe o _ => PyExprNoTmpFrom nt o
  | .PECmp _ l r => PyExprNoTmpFrom nt l ∧ PyExprNoTmpFrom nt r
  | .PEGet a i => PyExprNoTmpFrom nt a ∧ PyExprNoTmpFrom nt i
  | .PESlice a has_lo lo has_hi hi =>
      PyExprNoTmpFrom nt a ∧
      (has_lo = true → PyExprNoTmpFrom nt lo) ∧
      (has_hi = true → PyExprNoTmpFrom nt hi)
  | .PELen a => PyExprNoTmpFrom nt a
  | .PEList elems => ∀ x ∈ elems.toList, PyExprNoTmpFrom nt x
  | .PECall _ args | .PEApply _ args => ∀ x ∈ args.toList, PyExprNoTmpFrom nt x
termination_by e => sizeOf e
decreasing_by
  all_goals
    try (have := sizeOf_mem_array ‹_›; simp +arith at *; omega)
    try (simp +arith)

/-- Lowered `LeanExpr` references no temp name `_t<k>` with `k ≥ nt`. -/
def LeanExprNoTmpFrom (nt : Int) : LeanExpr → Prop
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone => True
  | .LEVar x => ∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k
  | .LEBinOp _ l r => LeanExprNoTmpFrom nt l ∧ LeanExprNoTmpFrom nt r
  | .LEUnOp _ o | .LEAscribe o _ => LeanExprNoTmpFrom nt o
  | .LECmp _ l r => LeanExprNoTmpFrom nt l ∧ LeanExprNoTmpFrom nt r
  | .LEPySlice a has_lo lo has_hi hi =>
      LeanExprNoTmpFrom nt a ∧
      (has_lo = true → LeanExprNoTmpFrom nt lo) ∧
      (has_hi = true → LeanExprNoTmpFrom nt hi)
  | .LESizeInt a => LeanExprNoTmpFrom nt a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoTmpFrom nt x
  | .LECall _ args | .LEApply _ args => ∀ x ∈ args.toList, LeanExprNoTmpFrom nt x
termination_by e => sizeOf e
decreasing_by
  all_goals
    try (have := sizeOf_mem_array ‹_›; simp +arith at *; omega)
    try (simp +arith)

private theorem pyExprNoTmpFrom_mono {e : PyExpr} {a b : Int} (hab : a ≤ b)
    (h : PyExprNoTmpFrom a e) : PyExprNoTmpFrom b e := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone => unfold PyExprNoTmpFrom; trivial
  | .PEVar x =>
    unfold PyExprNoTmpFrom at h ⊢
    intro k hk; exact h k (by omega)
  | .PEBinOp _ l r =>
    unfold PyExprNoTmpFrom at h ⊢
    exact ⟨pyExprNoTmpFrom_mono hab h.1, pyExprNoTmpFrom_mono hab h.2⟩
  | .PEUnOp _ o | .PEAscribe o _ =>
    unfold PyExprNoTmpFrom at h ⊢
    exact pyExprNoTmpFrom_mono hab h
  | .PECmp _ l r =>
    unfold PyExprNoTmpFrom at h ⊢
    exact ⟨pyExprNoTmpFrom_mono hab h.1, pyExprNoTmpFrom_mono hab h.2⟩
  | .PEGet x i =>
    unfold PyExprNoTmpFrom at h ⊢
    exact ⟨pyExprNoTmpFrom_mono hab h.1, pyExprNoTmpFrom_mono hab h.2⟩
  | .PESlice x has_lo lo has_hi hi =>
    unfold PyExprNoTmpFrom at h ⊢
    exact ⟨pyExprNoTmpFrom_mono hab h.1,
      fun hlo => pyExprNoTmpFrom_mono hab (h.2.1 hlo),
      fun hhi => pyExprNoTmpFrom_mono hab (h.2.2 hhi)⟩
  | .PELen x =>
    unfold PyExprNoTmpFrom at h ⊢
    exact pyExprNoTmpFrom_mono hab h
  | .PEList elems =>
    unfold PyExprNoTmpFrom at h ⊢
    intro x hx; exact pyExprNoTmpFrom_mono hab (h x hx)
  | .PECall _ args | .PEApply _ args =>
    unfold PyExprNoTmpFrom at h ⊢
    intro x hx; exact pyExprNoTmpFrom_mono hab (h x hx)
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

private theorem leanExprNoTmpFrom_mono {e : LeanExpr} {a b : Int} (hab : a ≤ b)
    (h : LeanExprNoTmpFrom a e) : LeanExprNoTmpFrom b e := by
  match e with
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone => unfold LeanExprNoTmpFrom; trivial
  | .LEVar x =>
    unfold LeanExprNoTmpFrom at h ⊢
    intro k hk; exact h k (by omega)
  | .LEBinOp _ l r =>
    unfold LeanExprNoTmpFrom at h ⊢
    exact ⟨leanExprNoTmpFrom_mono hab h.1, leanExprNoTmpFrom_mono hab h.2⟩
  | .LEUnOp _ o | .LEAscribe o _ =>
    unfold LeanExprNoTmpFrom at h ⊢
    exact leanExprNoTmpFrom_mono hab h
  | .LECmp _ l r =>
    unfold LeanExprNoTmpFrom at h ⊢
    exact ⟨leanExprNoTmpFrom_mono hab h.1, leanExprNoTmpFrom_mono hab h.2⟩
  | .LEPySlice x has_lo lo has_hi hi =>
    unfold LeanExprNoTmpFrom at h ⊢
    exact ⟨leanExprNoTmpFrom_mono hab h.1,
      fun hlo => leanExprNoTmpFrom_mono hab (h.2.1 hlo),
      fun hhi => leanExprNoTmpFrom_mono hab (h.2.2 hhi)⟩
  | .LESizeInt x =>
    unfold LeanExprNoTmpFrom at h ⊢
    exact leanExprNoTmpFrom_mono hab h
  | .LEArray elems =>
    unfold LeanExprNoTmpFrom at h ⊢
    intro x hx; exact leanExprNoTmpFrom_mono hab (h x hx)
  | .LECall _ args | .LEApply _ args =>
    unfold LeanExprNoTmpFrom at h ⊢
    intro x hx; exact leanExprNoTmpFrom_mono hab (h x hx)
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

/-- Two environments agree on every variable that is NOT `_t<k>` for `k ≥ nt`. -/
def AgreeOutsideFrom (nt : Int) (env1 env2 : Env) : Prop :=
  ∀ x : String, (∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k) → env1 x = env2 x

private theorem agreeOutsideFrom_refl (nt : Int) (env : Env) : AgreeOutsideFrom nt env env :=
  fun _ _ => rfl

private theorem agreeOutsideFrom_trans {a b : Int} (hab : a ≤ b) {e1 e2 e3 : Env}
    (h12 : AgreeOutsideFrom a e1 e2) (h23 : AgreeOutsideFrom b e2 e3) :
    AgreeOutsideFrom a e1 e3 := by
  intro x hx
  rw [h12 x hx, h23 x (fun k hk => hx k (by omega))]

private theorem agreeOutsideFrom_set {nt k : Int} (hk : nt ≤ k) (env : Env) (v : Val) :
    AgreeOutsideFrom nt env (Env.set env (tmp_name_spec k) v) := by
  intro x hx
  have hne : x ≠ tmp_name_spec k := hx k hk
  simp [Env.set, hne]

private theorem evalPyExpr_agree (fnEnv : FnEnv) {env1 env2 : Env} {nt : Int}
    (hagree : AgreeOutsideFrom nt env1 env2) (e : PyExpr) (hno : PyExprNoTmpFrom nt e) :
    evalPyExpr fnEnv env1 e = evalPyExpr fnEnv env2 e := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone => unfold evalPyExpr; rfl
  | .PEVar x =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [hagree x hno]
  | .PEBinOp op l r =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [evalPyExpr_agree fnEnv hagree l hno.1, evalPyExpr_agree fnEnv hagree r hno.2]
  | .PEUnOp _ o | .PEAscribe o _ =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [evalPyExpr_agree fnEnv hagree o hno]
  | .PECmp op l r =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [evalPyExpr_agree fnEnv hagree l hno.1, evalPyExpr_agree fnEnv hagree r hno.2]
  | .PEGet a i =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [evalPyExpr_agree fnEnv hagree a hno.1, evalPyExpr_agree fnEnv hagree i hno.2]
  | .PESlice a has_lo lo has_hi hi =>
    unfold PyExprNoTmpFrom at hno
    have ha := evalPyExpr_agree fnEnv hagree a hno.1
    cases has_lo <;> cases has_hi
    · unfold evalPyExpr; simp only [ha, Bool.false_eq_true, ↓reduceIte]
    · have hh := evalPyExpr_agree fnEnv hagree hi (hno.2.2 rfl)
      unfold evalPyExpr; simp only [ha, hh, Bool.false_eq_true, ↓reduceIte]
    · have hl := evalPyExpr_agree fnEnv hagree lo (hno.2.1 rfl)
      unfold evalPyExpr; simp only [ha, hl, Bool.false_eq_true, ↓reduceIte]
    · have hl := evalPyExpr_agree fnEnv hagree lo (hno.2.1 rfl)
      have hh := evalPyExpr_agree fnEnv hagree hi (hno.2.2 rfl)
      unfold evalPyExpr; simp only [ha, hl, hh, ↓reduceIte]
  | .PELen a =>
    unfold PyExprNoTmpFrom at hno
    unfold evalPyExpr
    rw [evalPyExpr_agree fnEnv hagree a hno]
  | .PEList elems =>
    unfold PyExprNoTmpFrom at hno
    have hlist : ∀ acc, evalPyList fnEnv env1 elems.toList acc =
        evalPyList fnEnv env2 elems.toList acc := by
      suffices ∀ (xs : List PyExpr) (acc : Array Val),
          (∀ x ∈ xs, evalPyExpr fnEnv env1 x = evalPyExpr fnEnv env2 x) →
          evalPyList fnEnv env1 xs acc = evalPyList fnEnv env2 xs acc by
        intro acc
        exact this elems.toList acc (fun x hx => evalPyExpr_agree fnEnv hagree x (hno x hx))
      intro xs
      induction xs with
      | nil => intro acc _; unfold evalPyList; rfl
      | cons x t ih =>
        intro acc hall
        conv => lhs; unfold evalPyList
        conv => rhs; unfold evalPyList
        simp only [hall x (List.mem_cons_self ..), bind, Except.bind]
        cases evalPyExpr fnEnv env2 x with
        | error err => rfl
        | ok v => exact ih (acc.push v) (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    unfold evalPyExpr
    rw [hlist #[]]
  | .PECall _ args | .PEApply _ args =>
    unfold PyExprNoTmpFrom at hno
    have hlist : ∀ acc, evalPyList fnEnv env1 args.toList acc =
        evalPyList fnEnv env2 args.toList acc := by
      suffices ∀ (xs : List PyExpr) (acc : Array Val),
          (∀ x ∈ xs, evalPyExpr fnEnv env1 x = evalPyExpr fnEnv env2 x) →
          evalPyList fnEnv env1 xs acc = evalPyList fnEnv env2 xs acc by
        intro acc
        exact this args.toList acc (fun x hx => evalPyExpr_agree fnEnv hagree x (hno x hx))
      intro xs
      induction xs with
      | nil => intro acc _; unfold evalPyList; rfl
      | cons x t ih =>
        intro acc hall
        conv => lhs; unfold evalPyList
        conv => rhs; unfold evalPyList
        simp only [hall x (List.mem_cons_self ..), bind, Except.bind]
        cases evalPyExpr fnEnv env2 x with
        | error err => rfl
        | ok v => exact ih (acc.push v) (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    unfold evalPyExpr
    rw [hlist #[]]
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

private theorem evalLeanExpr_agree (fnEnv : FnEnv) {env1 env2 : Env} {nt : Int}
    (hagree : AgreeOutsideFrom nt env1 env2) (e : LeanExpr) (hno : LeanExprNoTmpFrom nt e) :
    evalLeanExpr fnEnv env1 e = evalLeanExpr fnEnv env2 e := by
  match e with
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone => unfold evalLeanExpr; rfl
  | .LEVar x =>
    unfold LeanExprNoTmpFrom at hno
    unfold evalLeanExpr
    rw [hagree x hno]
  | .LEBinOp op l r =>
    unfold LeanExprNoTmpFrom at hno
    unfold evalLeanExpr
    rw [evalLeanExpr_agree fnEnv hagree l hno.1, evalLeanExpr_agree fnEnv hagree r hno.2]
  | .LEUnOp _ o | .LEAscribe o _ =>
    unfold LeanExprNoTmpFrom at hno
    unfold evalLeanExpr
    rw [evalLeanExpr_agree fnEnv hagree o hno]
  | .LECmp op l r =>
    unfold LeanExprNoTmpFrom at hno
    unfold evalLeanExpr
    rw [evalLeanExpr_agree fnEnv hagree l hno.1, evalLeanExpr_agree fnEnv hagree r hno.2]
  | .LEPySlice a has_lo lo has_hi hi =>
    unfold LeanExprNoTmpFrom at hno
    have ha := evalLeanExpr_agree fnEnv hagree a hno.1
    cases has_lo <;> cases has_hi
    · unfold evalLeanExpr; simp only [ha, Bool.false_eq_true, ↓reduceIte]
    · have hh := evalLeanExpr_agree fnEnv hagree hi (hno.2.2 rfl)
      unfold evalLeanExpr; simp only [ha, hh, Bool.false_eq_true, ↓reduceIte]
    · have hl := evalLeanExpr_agree fnEnv hagree lo (hno.2.1 rfl)
      unfold evalLeanExpr; simp only [ha, hl, Bool.false_eq_true, ↓reduceIte]
    · have hl := evalLeanExpr_agree fnEnv hagree lo (hno.2.1 rfl)
      have hh := evalLeanExpr_agree fnEnv hagree hi (hno.2.2 rfl)
      unfold evalLeanExpr; simp only [ha, hl, hh, ↓reduceIte]
  | .LESizeInt a =>
    unfold LeanExprNoTmpFrom at hno
    unfold evalLeanExpr
    rw [evalLeanExpr_agree fnEnv hagree a hno]
  | .LEArray elems =>
    unfold LeanExprNoTmpFrom at hno
    have hlist : ∀ acc, evalLeanList fnEnv env1 elems.toList acc =
        evalLeanList fnEnv env2 elems.toList acc := by
      suffices ∀ (xs : List LeanExpr) (acc : Array Val),
          (∀ x ∈ xs, evalLeanExpr fnEnv env1 x = evalLeanExpr fnEnv env2 x) →
          evalLeanList fnEnv env1 xs acc = evalLeanList fnEnv env2 xs acc by
        intro acc
        exact this elems.toList acc (fun x hx => evalLeanExpr_agree fnEnv hagree x (hno x hx))
      intro xs
      induction xs with
      | nil => intro acc _; unfold evalLeanList; rfl
      | cons x t ih =>
        intro acc hall
        conv => lhs; unfold evalLeanList
        conv => rhs; unfold evalLeanList
        rw [hall x (List.mem_cons_self ..)]
        exact ih _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    unfold evalLeanExpr
    rw [hlist #[]]
  | .LECall _ args | .LEApply _ args =>
    unfold LeanExprNoTmpFrom at hno
    have hlist : ∀ acc, evalLeanList fnEnv env1 args.toList acc =
        evalLeanList fnEnv env2 args.toList acc := by
      suffices ∀ (xs : List LeanExpr) (acc : Array Val),
          (∀ x ∈ xs, evalLeanExpr fnEnv env1 x = evalLeanExpr fnEnv env2 x) →
          evalLeanList fnEnv env1 xs acc = evalLeanList fnEnv env2 xs acc by
        intro acc
        exact this args.toList acc (fun x hx => evalLeanExpr_agree fnEnv hagree x (hno x hx))
      intro xs
      induction xs with
      | nil => intro acc _; unfold evalLeanList; rfl
      | cons x t ih =>
        intro acc hall
        conv => lhs; unfold evalLeanList
        conv => rhs; unfold evalLeanList
        rw [hall x (List.mem_cons_self ..)]
        exact ih _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    unfold evalLeanExpr
    rw [hlist #[]]
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

private theorem evalPyList_nil (fnEnv : FnEnv) (env : Env) (acc : Array Val) :
    evalPyList fnEnv env [] acc = .ok acc := by
  unfold evalPyList; rfl

private theorem evalPyList_cons (fnEnv : FnEnv) (env : Env) (a : PyExpr) (t : List PyExpr) (acc : Array Val) :
    evalPyList fnEnv env (a :: t) acc = (do
      let v ← evalPyExpr fnEnv env a
      evalPyList fnEnv env t (acc.push v)) := by
  conv => lhs; unfold evalPyList

private theorem evalLeanExpr_LEVar (fnEnv : FnEnv) (env : Env) (x : String) :
    evalLeanExpr fnEnv env (.LEVar x) = (env x).getD .vNone := by
  unfold evalLeanExpr; rfl

private theorem evalLeanExpr_LEBinOp (fnEnv : FnEnv) (env : Env) (op : PyBinOp) (l r : LeanExpr) :
    evalLeanExpr fnEnv env (.LEBinOp op l r) =
      evalPureBinOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LEUnOp (fnEnv : FnEnv) (env : Env) (op : PyUnOp) (o : LeanExpr) :
    evalLeanExpr fnEnv env (.LEUnOp op o) = evalUnOp op (evalLeanExpr fnEnv env o) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LEAscribe (fnEnv : FnEnv) (env : Env) (o : LeanExpr)
    (ty : LeanType) :
    evalLeanExpr fnEnv env (.LEAscribe o ty) = evalLeanExpr fnEnv env o := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LECmp (fnEnv : FnEnv) (env : Env) (op : PyCmpOp) (l r : LeanExpr) :
    evalLeanExpr fnEnv env (.LECmp op l r) =
      evalCmpOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LESizeInt (fnEnv : FnEnv) (env : Env) (a : LeanExpr) :
    evalLeanExpr fnEnv env (.LESizeInt a) = evalLenVal (evalLeanExpr fnEnv env a) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LEPySlice (fnEnv : FnEnv) (env : Env)
    (a : LeanExpr) (has_lo : Bool) (lo : LeanExpr) (has_hi : Bool) (hi : LeanExpr) :
    evalLeanExpr fnEnv env (.LEPySlice a has_lo lo has_hi hi) =
      evalSliceVal (evalLeanExpr fnEnv env a)
        (if has_lo then some (evalLeanExpr fnEnv env lo) else none)
        (if has_hi then some (evalLeanExpr fnEnv env hi) else none) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LEArray (fnEnv : FnEnv) (env : Env) (elems : Array LeanExpr) :
    evalLeanExpr fnEnv env (.LEArray elems) = .vArray (evalLeanList fnEnv env elems.toList #[]) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LECall (fnEnv : FnEnv) (env : Env) (fn : String) (args : Array LeanExpr) :
    evalLeanExpr fnEnv env (.LECall fn args) = fnEnv fn (evalLeanList fnEnv env args.toList #[]) := by
  conv => lhs; unfold evalLeanExpr

private theorem evalLeanExpr_LEApply (fnEnv : FnEnv) (env : Env) (op : PurePrimitive)
    (args : Array LeanExpr) :
    evalLeanExpr fnEnv env (.LEApply op args) =
      evalPrimitive op (evalLeanList fnEnv env args.toList #[]) := by
  unfold evalLeanExpr
  rfl

private theorem evalLeanList_nil (fnEnv : FnEnv) (env : Env) (acc : Array Val) :
    evalLeanList fnEnv env [] acc = acc := by
  unfold evalLeanList; rfl

private theorem evalLeanList_cons (fnEnv : FnEnv) (env : Env) (a : LeanExpr) (t : List LeanExpr) (acc : Array Val) :
    evalLeanList fnEnv env (a :: t) acc = evalLeanList fnEnv env t (acc.push (evalLeanExpr fnEnv env a)) := by
  conv => lhs; unfold evalLeanList

private theorem evalLeanList_append (fnEnv : FnEnv) (env : Env) (l1 l2 : List LeanExpr) (acc : Array Val) :
    evalLeanList fnEnv env (l1 ++ l2) acc =
      evalLeanList fnEnv env l2 (evalLeanList fnEnv env l1 acc) := by
  induction l1 generalizing acc with
  | nil => simp [evalLeanList_nil]
  | cons a t ih =>
    simp only [List.cons_append, evalLeanList_cons]
    exact ih (acc.push (evalLeanExpr fnEnv env a))

private theorem evalLeanList_agree (fnEnv : FnEnv) {env1 env2 : Env} {nt : Int}
    (hagree : AgreeOutsideFrom nt env1 env2) (xs : List LeanExpr)
    (hno : ∀ x ∈ xs, LeanExprNoTmpFrom nt x) (acc : Array Val) :
    evalLeanList fnEnv env1 xs acc = evalLeanList fnEnv env2 xs acc := by
  induction xs generalizing acc with
  | nil => simp [evalLeanList_nil]
  | cons a t ih =>
    simp only [evalLeanList_cons, evalLeanExpr_agree fnEnv hagree a (hno a (List.mem_cons_self ..))]
    exact ih (fun y hy => hno y (List.mem_cons_of_mem _ hy)) _

private theorem env_set_self (env : Env) (x : String) (v : Val) :
    (Env.set env x v x).getD Val.vNone = v := by
  simp [Env.set]

/-- Full inductive invariant for `lower_expr_spec`:
1. Monotonicity (`nt ≤ nt'`)
2. Hygiene (`LeanExprNoTmpFrom nt' lexpr`)
3. Frame preservation (`AgreeOutsideFrom nt env env'`)
4. Exact big-step semantic preservation (values AND left-to-right `PyError`s). -/
private def LowerExprInv (fnEnv : FnEnv) (e : PyExpr) (nt : Int) : Prop :=
  let res := lower_expr_spec e nt
  nt ≤ res.1 ∧
  LeanExprNoTmpFrom res.1 res.2.2 ∧
  ∀ env : Env,
    (∀ env', execBindStmts fnEnv env res.2.1.toList = .ok env' → AgreeOutsideFrom nt env env') ∧
    ((do
      let env' ← execBindStmts fnEnv env res.2.1.toList
      return evalLeanExpr fnEnv env' res.2.2) = evalPyExpr fnEnv env e)

private theorem foldl_eval_list (fnEnv : FnEnv) (xs : List PyExpr)
    (hxs : ∀ x ∈ xs, ∀ nt, 0 ≤ nt → PyExprNoTmpFrom nt x → LowerExprInv fnEnv x nt)
    (nt0 : Int) (hnt0 : 0 ≤ nt0) (nt_base : Int) (hbase : nt_base ≤ nt0)
    (hno_xs : ∀ x ∈ xs, PyExprNoTmpFrom nt_base x)
    (st0 : Array LeanStmt) (es0 : Array LeanExpr)
    (hes0_no : ∀ e ∈ es0.toList, LeanExprNoTmpFrom nt0 e)
    (env0 : Env)
    (hst0_agree : ∀ env', execBindStmts fnEnv env0 st0.toList = .ok env' → AgreeOutsideFrom nt_base env0 env') :
    let res := xs.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
      let p := lower_expr_spec x acc.1
      (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt0, st0, es0)
    nt0 ≤ res.1 ∧
    (∀ e ∈ res.2.2.toList, LeanExprNoTmpFrom res.1 e) ∧
    (∀ env', execBindStmts fnEnv env0 res.2.1.toList = .ok env' → AgreeOutsideFrom nt_base env0 env') ∧
    ((do
      let env' ← execBindStmts fnEnv env0 res.2.1.toList
      return evalLeanList fnEnv env' res.2.2.toList #[]) =
     (do
      let env1 ← execBindStmts fnEnv env0 st0.toList
      evalPyList fnEnv env0 xs (evalLeanList fnEnv env1 es0.toList #[]))) := by
  induction xs generalizing nt0 st0 es0 with
  | nil =>
    refine ⟨Int.le_refl _, hes0_no, hst0_agree, ?_⟩
    simp only [List.foldl_nil, evalPyList_nil, bind, Except.bind, pure, Except.pure]
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha_no_base : PyExprNoTmpFrom nt_base a := hno_xs a (List.mem_cons_self ..)
    have ha_no : PyExprNoTmpFrom nt0 a := pyExprNoTmpFrom_mono hbase ha_no_base
    have ha := hxs a (List.mem_cons_self ..) nt0 hnt0 ha_no
    unfold LowerExprInv at ha
    rcases hpa : lower_expr_spec a nt0 with ⟨nt1, sa, ea⟩
    rw [hpa] at ha
    rcases ha with ⟨ha_le, ha_lno, ha_sem⟩
    dsimp only
    have hnt1 : 0 ≤ nt1 := by omega
    have hbase1 : nt_base ≤ nt1 := by omega
    have hno_t : ∀ x ∈ t, PyExprNoTmpFrom nt_base x :=
      fun x hx => hno_xs x (List.mem_cons_of_mem _ hx)
    have hes1_no : ∀ e ∈ (es0.push ea).toList, LeanExprNoTmpFrom nt1 e := by
      intro e he
      rw [mem_push_toList] at he
      rcases he with he | rfl
      · exact leanExprNoTmpFrom_mono ha_le (hes0_no e he)
      · exact ha_lno
    have hst1_agree : ∀ env', execBindStmts fnEnv env0 (st0 ++ sa).toList = .ok env' →
        AgreeOutsideFrom nt_base env0 env' := by
      intro env' hok
      rw [Array.toList_append, execBindStmts_append] at hok
      simp only [bind, Except.bind] at hok
      cases h1 : execBindStmts fnEnv env0 st0.toList with
      | error err => rw [h1] at hok; cases hok
      | ok env1 =>
        rw [h1] at hok
        exact agreeOutsideFrom_trans hbase (hst0_agree env1 h1) ((ha_sem env1).1 env' hok)
    have hrec := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) nt1 hnt1 hbase1 hno_t
      (st0 ++ sa) (es0.push ea) hes1_no hst1_agree
    rcases hrec with ⟨hr_le, hr_no, hr_agree, hr_sem⟩
    refine ⟨Int.le_trans ha_le hr_le, hr_no, hr_agree, ?_⟩
    rw [hr_sem]
    simp only [Array.toList_append, execBindStmts_append, evalPyList_cons, bind, Except.bind]
    cases h1 : execBindStmts fnEnv env0 st0.toList with
    | error err => rfl
    | ok env1 =>
      dsimp only
      have hagree01 : AgreeOutsideFrom nt_base env0 env1 := hst0_agree env1 h1
      have hpy_eq : evalPyExpr fnEnv env1 a = evalPyExpr fnEnv env0 a :=
        (evalPyExpr_agree fnEnv hagree01 a ha_no_base).symm
      have ha_eval := (ha_sem env1).2
      rw [hpy_eq] at ha_eval
      simp only [bind, Except.bind, pure, Except.pure] at ha_eval
      cases h2 : execBindStmts fnEnv env1 sa.toList with
      | error err =>
        rw [h2] at ha_eval
        rw [← ha_eval]
      | ok env2 =>
        rw [h2] at ha_eval
        rw [← ha_eval]
        dsimp only
        have hagree12 : AgreeOutsideFrom nt0 env1 env2 := (ha_sem env1).1 env2 h2
        rw [Array.toList_push, evalLeanList_append, evalLeanList_cons, evalLeanList_nil]
        rw [evalLeanList_agree fnEnv hagree12 es0.toList hes0_no #[]]

private theorem lower_bool_binop_inv
    (fnEnv : FnEnv) (skipValue : Bool) (l r : PyExpr)
    (nt nt1 nt2 : Int) (sl sr : Array LeanStmt) (el er : LeanExpr)
    (hnt : 0 ≤ nt) (hle1 : nt ≤ nt1) (hle2 : nt1 ≤ nt2)
    (hrNo : PyExprNoTmpFrom nt r)
    (hel : LeanExprNoTmpFrom nt1 el) (her : LeanExprNoTmpFrom nt2 er)
    (hl : ∀ env,
      (∀ env', execBindStmts fnEnv env sl.toList = .ok env' → AgreeOutsideFrom nt env env') ∧
      (do let env' ← execBindStmts fnEnv env sl.toList
          return evalLeanExpr fnEnv env' el) = evalPyExpr fnEnv env l)
    (hr : ∀ env,
      (∀ env', execBindStmts fnEnv env sr.toList = .ok env' → AgreeOutsideFrom nt1 env env') ∧
      (do let env' ← execBindStmts fnEnv env sr.toList
          return evalLeanExpr fnEnv env' er) = evalPyExpr fnEnv env r) :
    let op := boolOperator skipValue
    let res := lower_bool_binop_spec op skipValue nt2 sl el sr er
    nt ≤ res.1 ∧ LeanExprNoTmpFrom res.1 res.2.2 ∧
    ∀ env,
      (∀ env', execBindStmts fnEnv env res.2.1.toList = .ok env' → AgreeOutsideFrom nt env env') ∧
      (do let env' ← execBindStmts fnEnv env res.2.1.toList
          return evalLeanExpr fnEnv env' res.2.2) = evalPyExpr fnEnv env (.PEBinOp op l r) := by
  have hsem (env : Env) :
      (do
        let env1 ← execBindStmts fnEnv env sl.toList
        let vl := evalLeanExpr fnEnv env1 el
        if matchesBool vl skipValue then
          return vl
        else
          let env2 ← execBindStmts fnEnv env1 sr.toList
          return evalPureBinOp (boolOperator skipValue) vl (evalLeanExpr fnEnv env2 er)) =
        evalPyExpr fnEnv env (.PEBinOp (boolOperator skipValue) l r) := by
    conv => rhs; unfold evalPyExpr
    rw [← (hl env).2]
    cases h1 : execBindStmts fnEnv env sl.toList with
    | error err => rfl
    | ok env1 =>
      simp only [bind, Except.bind, pure, Except.pure, shortCircuit_boolOperator]
      rw [evalPyExpr_agree fnEnv ((hl env).1 env1 h1) r hrNo, ← (hr env1).2]
      split
      · rfl
      · cases execBindStmts fnEnv env1 sr.toList <;>
          simp [bind, Except.bind, pure, Except.pure, evalPyBinOp_boolOperator]
  by_cases hempty : sr = #[]
  · subst sr
    simp only [lower_bool_binop_spec, Id.run, id_pure_eq,
      Array.size_empty, Int.natCast_zero, Int.reduceBEq, ↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [LeanExprNoTmpFrom] using And.intro (leanExprNoTmpFrom_mono hle2 hel) her
    · intro env
      refine ⟨(hl env).1, ?_⟩
      rw [← hsem env]
      simp only [execBindStmts, bind, Except.bind, pure, Except.pure]
      cases execBindStmts fnEnv env sl.toList with
      | error err => rfl
      | ok env1 =>
        dsimp only
        rw [evalLeanExpr_LEBinOp]
        split
        · rename_i hskip
          rcases evalPureBinOp_skipped skipValue (evalLeanExpr fnEnv env1 el)
            (evalLeanExpr fnEnv env1 er) with h | h
          · rw [h]
          · simp [h] at hskip
        · rfl
  · have hsize : ¬ ((sr.size : Int) == 0) = true := by
      simpa [beq_iff_eq, Int.natCast_eq_zero, Array.size_eq_zero_iff] using hempty
    simp only [lower_bool_binop_spec, Id.run, id_pure_eq,
      hsize, Bool.false_eq_true, ↓reduceIte, Array.empty_append]
    refine ⟨by omega, ?_, ?_⟩
    · unfold LeanExprNoTmpFrom
      intro k hk heq
      have := tmp_name_spec_inj (by omega) (by omega) heq
      omega
    · intro env
      constructor
      · intro env' hok
        simp only [Array.toList_push, execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error err => simp [h1] at hok
        | ok env1 =>
          simp only [h1, execBindStmts, bind, Except.bind] at hok
          have ha := (hl env).1 env1 h1
          split at hok
          · cases hok
            exact agreeOutsideFrom_trans hle1 ha (agreeOutsideFrom_set (by omega) _ _)
          · cases h2 : execBindStmts fnEnv env1 sr.toList with
            | error err => simp [h2] at hok
            | ok env2 =>
              simp only [h2] at hok
              cases hok
              exact agreeOutsideFrom_trans hle1 ha (agreeOutsideFrom_trans hle2
                ((hr env1).1 env2 h2) (agreeOutsideFrom_set (Int.le_refl _) _ _))
      · rw [← hsem env]
        simp only [Array.toList_push, execBindStmts_append, bind, Except.bind, pure, Except.pure]
        cases execBindStmts fnEnv env sl.toList with
        | error err => rfl
        | ok env1 =>
          by_cases hskip : matchesBool (evalLeanExpr fnEnv env1 el) skipValue = true
          · simp [execBindStmts, hskip, evalLeanExpr_LEVar, env_set_self]
          · simp only [execBindStmts, bind, Except.bind, hskip]
            cases execBindStmts fnEnv env1 sr.toList <;> simp [evalLeanExpr_LEVar, env_set_self]

private theorem lower_expr_inv (fnEnv : FnEnv) (e : PyExpr) (nt : Int)
    (hnt : 0 ≤ nt) (hno : PyExprNoTmpFrom nt e) : LowerExprInv fnEnv e nt := by
  match e with
  | .PEInt v =>
    unfold LowerExprInv lower_expr_spec
    refine ⟨Int.le_refl _, by unfold LeanExprNoTmpFrom; trivial, fun env => ⟨fun _ h => by
      simp only [Id.run, id_pure_eq, Array.toList_empty, execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _,
      by simp only [Id.run, Array.toList_empty, execBindStmts, bind, Except.bind, pure, Except.pure]; unfold evalLeanExpr evalPyExpr; rfl⟩⟩
  | .PEBool b =>
    unfold LowerExprInv lower_expr_spec
    refine ⟨Int.le_refl _, by unfold LeanExprNoTmpFrom; trivial, fun env => ⟨fun _ h => by
      simp only [Id.run, id_pure_eq, Array.toList_empty, execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _,
      by simp only [Id.run, Array.toList_empty, execBindStmts, bind, Except.bind, pure, Except.pure]; unfold evalLeanExpr evalPyExpr; rfl⟩⟩
  | .PEStr s =>
    unfold LowerExprInv lower_expr_spec
    refine ⟨Int.le_refl _, by unfold LeanExprNoTmpFrom; trivial, fun env => ⟨fun _ h => by
      simp only [Id.run, id_pure_eq, Array.toList_empty, execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _,
      by simp only [Id.run, Array.toList_empty, execBindStmts, bind, Except.bind, pure, Except.pure]; unfold evalLeanExpr evalPyExpr; rfl⟩⟩
  | .PENone =>
    unfold LowerExprInv lower_expr_spec
    refine ⟨Int.le_refl _, by unfold LeanExprNoTmpFrom; trivial, fun env => ⟨fun _ h => by
      simp only [Id.run, id_pure_eq, Array.toList_empty, execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _,
      by simp only [Id.run, Array.toList_empty, execBindStmts, bind, Except.bind, pure, Except.pure]; unfold evalLeanExpr evalPyExpr; rfl⟩⟩
  | .PEVar x =>
    unfold PyExprNoTmpFrom at hno
    unfold LowerExprInv lower_expr_spec
    refine ⟨Int.le_refl _, by unfold LeanExprNoTmpFrom; exact hno, fun env => ⟨fun _ h => by
      simp only [Id.run, id_pure_eq, Array.toList_empty, execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _,
      by simp only [Id.run, Array.toList_empty, execBindStmts, bind, Except.bind, pure, Except.pure]; unfold evalLeanExpr evalPyExpr; rfl⟩⟩
  | .PEBinOp op l r =>
    unfold PyExprNoTmpFrom at hno
    have hl := lower_expr_inv fnEnv l nt hnt hno.1
    unfold LowerExprInv at hl
    rcases hpl : lower_expr_spec l nt with ⟨nt1, sl, el⟩
    rw [hpl] at hl
    rcases hl with ⟨hl_le, hl_no, hl_sem⟩
    have hnt1 : 0 ≤ nt1 := by omega
    have hr := lower_expr_inv fnEnv r nt1 hnt1 (pyExprNoTmpFrom_mono hl_le hno.2)
    unfold LowerExprInv at hr
    rcases hpr : lower_expr_spec r nt1 with ⟨nt2, sr, er⟩
    rw [hpr] at hr
    rcases hr with ⟨hr_le, hr_no, hr_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpl, hpr]
    cases op with
    | OpFloorDiv =>
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; intro k hk heq; have := tmp_name_spec_inj (by omega) (by omega) heq; omega, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.empty_append, Array.toList_push, Array.toList_append,
          execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          cases h2 : execBindStmts fnEnv env1 sr.toList with
          | error _ => rw [h2] at hok; cases hok
          | ok env2 =>
            rw [h2] at hok; dsimp only at hok
            simp only [execBindStmts, bind, Except.bind] at hok
            cases h3 : execMonadicOp fnEnv env2 (LeanMonadicOp.MOPyDiv el er) with
            | error _ => rw [h3] at hok; cases hok
            | ok v =>
              rw [h3] at hok; dsimp only at hok
              have hEq : Env.set env2 (tmp_name_spec nt2) v = env' := Except.ok.inj hok
              subst hEq
              have ha1 := (hl_sem env).1 env1 h1
              have ha2 := (hr_sem env1).1 env2 h2
              have ha3 := agreeOutsideFrom_set (nt := nt2) (Int.le_refl _) env2 v
              exact agreeOutsideFrom_trans hl_le ha1 (agreeOutsideFrom_trans hr_le ha2 ha3)
      · simp only [Array.empty_append, Array.toList_push, Array.toList_append,
          execBindStmts_append, bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [bind, Except.bind, shortCircuit, Bool.false_eq_true, ↓reduceIte]
        have hl_ev := (hl_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at hl_ev
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error err => rw [h1] at hl_ev; rw [← hl_ev]
        | ok env1 =>
          rw [h1] at hl_ev; rw [← hl_ev]; dsimp only
          have hagree01 := (hl_sem env).1 env1 h1
          have hr_ev := (hr_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 r hno.2).symm] at hr_ev
          simp only [bind, Except.bind, pure, Except.pure] at hr_ev
          cases h2 : execBindStmts fnEnv env1 sr.toList with
          | error err => rw [h2] at hr_ev; rw [← hr_ev]
          | ok env2 =>
            rw [h2] at hr_ev; rw [← hr_ev]; dsimp only
            have hagree12 := (hr_sem env1).1 env2 h2
            have hl_stable := evalLeanExpr_agree fnEnv hagree12 el hl_no
            simp only [execBindStmts, execMonadicOp, evalPyBinOp, hl_stable, bind, Except.bind]
            cases evalLeanExpr fnEnv env2 el <;> cases evalLeanExpr fnEnv env2 er <;>
              simp [evalPureBinOp, evalLeanExpr_LEVar, env_set_self]
            rename_i a b
            cases pyDiv a b <;> simp [pure, Except.pure, env_set_self]
    | OpMod =>
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; intro k hk heq; have := tmp_name_spec_inj (by omega) (by omega) heq; omega, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.empty_append, Array.toList_push, Array.toList_append,
          execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          cases h2 : execBindStmts fnEnv env1 sr.toList with
          | error _ => rw [h2] at hok; cases hok
          | ok env2 =>
            rw [h2] at hok; dsimp only at hok
            simp only [execBindStmts, bind, Except.bind] at hok
            cases h3 : execMonadicOp fnEnv env2 (LeanMonadicOp.MOPyMod el er) with
            | error _ => rw [h3] at hok; cases hok
            | ok v =>
              rw [h3] at hok; dsimp only at hok
              have hEq : Env.set env2 (tmp_name_spec nt2) v = env' := Except.ok.inj hok
              subst hEq
              have ha1 := (hl_sem env).1 env1 h1
              have ha2 := (hr_sem env1).1 env2 h2
              have ha3 := agreeOutsideFrom_set (nt := nt2) (Int.le_refl _) env2 v
              exact agreeOutsideFrom_trans hl_le ha1 (agreeOutsideFrom_trans hr_le ha2 ha3)
      · simp only [Array.empty_append, Array.toList_push, Array.toList_append,
          execBindStmts_append, bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [bind, Except.bind, shortCircuit, Bool.false_eq_true, ↓reduceIte]
        have hl_ev := (hl_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at hl_ev
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error err => rw [h1] at hl_ev; rw [← hl_ev]
        | ok env1 =>
          rw [h1] at hl_ev; rw [← hl_ev]; dsimp only
          have hagree01 := (hl_sem env).1 env1 h1
          have hr_ev := (hr_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 r hno.2).symm] at hr_ev
          simp only [bind, Except.bind, pure, Except.pure] at hr_ev
          cases h2 : execBindStmts fnEnv env1 sr.toList with
          | error err => rw [h2] at hr_ev; rw [← hr_ev]
          | ok env2 =>
            rw [h2] at hr_ev; rw [← hr_ev]; dsimp only
            have hagree12 := (hr_sem env1).1 env2 h2
            have hl_stable := evalLeanExpr_agree fnEnv hagree12 el hl_no
            simp only [execBindStmts, execMonadicOp, evalPyBinOp, hl_stable, bind, Except.bind]
            cases evalLeanExpr fnEnv env2 el <;> cases evalLeanExpr fnEnv env2 er <;>
              simp [evalPureBinOp, evalLeanExpr_LEVar, env_set_self]
            rename_i a b
            cases pyMod a b <;> simp [pure, Except.pure, env_set_self]
    | OpAnd =>
      exact lower_bool_binop_inv fnEnv false l r nt nt1 nt2 sl sr el er hnt hl_le hr_le hno.2
        hl_no hr_no hl_sem hr_sem
    | OpOr =>
      exact lower_bool_binop_inv fnEnv true l r nt nt1 nt2 sl sr el er hnt hl_le hr_le hno.2
        hl_no hr_no hl_sem hr_sem
    | OpAdd | OpSub | OpMul =>
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; exact ⟨leanExprNoTmpFrom_mono hr_le hl_no, hr_no⟩, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.empty_append, Array.toList_append, execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          exact agreeOutsideFrom_trans hl_le ((hl_sem env).1 env1 h1) ((hr_sem env1).1 env' hok)
      · simp only [Array.empty_append, Array.toList_append, execBindStmts_append,
          bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [bind, Except.bind, shortCircuit, Bool.false_eq_true, ↓reduceIte]
        have hl_ev := (hl_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at hl_ev
        cases h1 : execBindStmts fnEnv env sl.toList with
        | error err => rw [h1] at hl_ev; rw [← hl_ev]
        | ok env1 =>
          rw [h1] at hl_ev; rw [← hl_ev]; dsimp only
          have hagree01 := (hl_sem env).1 env1 h1
          have hr_ev := (hr_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 r hno.2).symm] at hr_ev
          simp only [bind, Except.bind, pure, Except.pure] at hr_ev
          cases h2 : execBindStmts fnEnv env1 sr.toList with
          | error err => rw [h2] at hr_ev; rw [← hr_ev]
          | ok env2 =>
            rw [h2] at hr_ev; rw [← hr_ev]; dsimp only
            have hagree12 := (hr_sem env1).1 env2 h2
            have hl_stable := evalLeanExpr_agree fnEnv hagree12 el hl_no
            simp only [evalLeanExpr_LEBinOp, evalPyBinOp, hl_stable]
  | .PEUnOp op o =>
    unfold PyExprNoTmpFrom at hno
    have ho := lower_expr_inv fnEnv o nt hnt hno
    unfold LowerExprInv at ho
    rcases hpo : lower_expr_spec o nt with ⟨nt1, so, eo⟩
    rw [hpo] at ho
    rcases ho with ⟨ho_le, ho_no, ho_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpo]
    refine ⟨ho_le, by unfold LeanExprNoTmpFrom; exact ho_no, fun env => ⟨(ho_sem env).1, ?_⟩⟩
    have ho_ev := (ho_sem env).2
    conv => rhs; unfold evalPyExpr
    simp only [bind, Except.bind, pure, Except.pure] at ho_ev ⊢
    cases h1 : execBindStmts fnEnv env so.toList with
    | error err => rw [h1] at ho_ev; rw [← ho_ev]
    | ok env1 => rw [h1] at ho_ev; rw [← ho_ev]; dsimp only; rw [evalLeanExpr_LEUnOp]
  | .PEAscribe o _ =>
    unfold PyExprNoTmpFrom at hno
    have ho := lower_expr_inv fnEnv o nt hnt hno
    unfold LowerExprInv at ho
    rcases hpo : lower_expr_spec o nt with ⟨nt1, so, eo⟩
    rw [hpo] at ho
    rcases ho with ⟨ho_le, ho_no, ho_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpo]
    refine ⟨ho_le, by unfold LeanExprNoTmpFrom; exact ho_no, fun env => ⟨(ho_sem env).1, ?_⟩⟩
    have ho_ev := (ho_sem env).2
    conv => rhs; unfold evalPyExpr
    simp only [bind, Except.bind, pure, Except.pure] at ho_ev ⊢
    cases h1 : execBindStmts fnEnv env so.toList with
    | error err => rw [h1] at ho_ev; rw [← ho_ev]
    | ok env1 => rw [h1] at ho_ev; rw [← ho_ev]; dsimp only; rw [evalLeanExpr_LEAscribe]
  | .PECmp op l r =>
    unfold PyExprNoTmpFrom at hno
    have hl := lower_expr_inv fnEnv l nt hnt hno.1
    unfold LowerExprInv at hl
    rcases hpl : lower_expr_spec l nt with ⟨nt1, sl, el⟩
    rw [hpl] at hl
    rcases hl with ⟨hl_le, hl_no, hl_sem⟩
    have hnt1 : 0 ≤ nt1 := by omega
    have hr := lower_expr_inv fnEnv r nt1 hnt1 (pyExprNoTmpFrom_mono hl_le hno.2)
    unfold LowerExprInv at hr
    rcases hpr : lower_expr_spec r nt1 with ⟨nt2, sr, er⟩
    rw [hpr] at hr
    rcases hr with ⟨hr_le, hr_no, hr_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpl, hpr]
    refine ⟨by omega, by unfold LeanExprNoTmpFrom; exact ⟨leanExprNoTmpFrom_mono hr_le hl_no, hr_no⟩, fun env => ?_⟩
    constructor
    · intro env' hok
      simp only [Array.empty_append, Array.toList_append, execBindStmts_append, bind, Except.bind] at hok
      cases h1 : execBindStmts fnEnv env sl.toList with
      | error _ => rw [h1] at hok; cases hok
      | ok env1 =>
        rw [h1] at hok; dsimp only at hok
        exact agreeOutsideFrom_trans hl_le ((hl_sem env).1 env1 h1) ((hr_sem env1).1 env' hok)
    · simp only [Array.empty_append, Array.toList_append, execBindStmts_append,
        bind, Except.bind, pure, Except.pure]
      conv => rhs; unfold evalPyExpr
      simp only [bind, Except.bind]
      have hl_ev := (hl_sem env).2
      simp only [bind, Except.bind, pure, Except.pure] at hl_ev
      cases h1 : execBindStmts fnEnv env sl.toList with
      | error err => rw [h1] at hl_ev; rw [← hl_ev]
      | ok env1 =>
        rw [h1] at hl_ev; rw [← hl_ev]; dsimp only
        have hagree01 := (hl_sem env).1 env1 h1
        have hr_ev := (hr_sem env1).2
        rw [(evalPyExpr_agree fnEnv hagree01 r hno.2).symm] at hr_ev
        simp only [bind, Except.bind, pure, Except.pure] at hr_ev
        cases h2 : execBindStmts fnEnv env1 sr.toList with
        | error err => rw [h2] at hr_ev; rw [← hr_ev]
        | ok env2 =>
          rw [h2] at hr_ev; rw [← hr_ev]; dsimp only
          have hagree12 := (hr_sem env1).1 env2 h2
          have hl_stable := evalLeanExpr_agree fnEnv hagree12 el hl_no
          simp only [evalLeanExpr_LECmp, hl_stable, pure, Except.pure]
  | .PEGet a i =>
    unfold PyExprNoTmpFrom at hno
    have ha := lower_expr_inv fnEnv a nt hnt hno.1
    unfold LowerExprInv at ha
    rcases hpa : lower_expr_spec a nt with ⟨nt1, sa, ea⟩
    rw [hpa] at ha
    rcases ha with ⟨ha_le, ha_no, ha_sem⟩
    have hnt1 : 0 ≤ nt1 := by omega
    have hi := lower_expr_inv fnEnv i nt1 hnt1 (pyExprNoTmpFrom_mono ha_le hno.2)
    unfold LowerExprInv at hi
    rcases hpi : lower_expr_spec i nt1 with ⟨nt2, si, ei⟩
    rw [hpi] at hi
    rcases hi with ⟨hi_le, hi_no, hi_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpa, hpi]
    refine ⟨by omega, by unfold LeanExprNoTmpFrom; intro k hk heq; have := tmp_name_spec_inj (by omega) (by omega) heq; omega, fun env => ?_⟩
    constructor
    · intro env' hok
      simp only [Array.empty_append, Array.toList_push, Array.toList_append,
        execBindStmts_append, bind, Except.bind] at hok
      cases h1 : execBindStmts fnEnv env sa.toList with
      | error _ => rw [h1] at hok; cases hok
      | ok env1 =>
        rw [h1] at hok; dsimp only at hok
        cases h2 : execBindStmts fnEnv env1 si.toList with
        | error _ => rw [h2] at hok; cases hok
        | ok env2 =>
          rw [h2] at hok; dsimp only at hok
          simp only [execBindStmts, bind, Except.bind] at hok
          cases h3 : execMonadicOp fnEnv env2 (LeanMonadicOp.MOPyGet ea ei) with
          | error _ => rw [h3] at hok; cases hok
          | ok v =>
            rw [h3] at hok; dsimp only at hok
            have hEq : Env.set env2 (tmp_name_spec nt2) v = env' := Except.ok.inj hok
            subst hEq
            have h12 := agreeOutsideFrom_trans ha_le ((ha_sem env).1 env1 h1) ((hi_sem env1).1 env2 h2)
            exact agreeOutsideFrom_trans (by omega) h12 (agreeOutsideFrom_set (Int.le_refl _) env2 v)
    · simp only [Array.empty_append, Array.toList_push, Array.toList_append,
        execBindStmts_append, bind, Except.bind, pure, Except.pure]
      conv => rhs; unfold evalPyExpr
      simp only [bind, Except.bind]
      have ha_ev := (ha_sem env).2
      simp only [bind, Except.bind, pure, Except.pure] at ha_ev
      cases h1 : execBindStmts fnEnv env sa.toList with
      | error err => rw [h1] at ha_ev; rw [← ha_ev]
      | ok env1 =>
        rw [h1] at ha_ev; rw [← ha_ev]; dsimp only
        have hagree01 := (ha_sem env).1 env1 h1
        have hi_ev := (hi_sem env1).2
        rw [(evalPyExpr_agree fnEnv hagree01 i hno.2).symm] at hi_ev
        simp only [bind, Except.bind, pure, Except.pure] at hi_ev
        cases h2 : execBindStmts fnEnv env1 si.toList with
        | error err => rw [h2] at hi_ev; rw [← hi_ev]
        | ok env2 =>
          rw [h2] at hi_ev; rw [← hi_ev]; dsimp only
          have hagree12 := (hi_sem env1).1 env2 h2
          have ha_stable := evalLeanExpr_agree fnEnv hagree12 ea ha_no
          simp only [execBindStmts, execMonadicOp, ha_stable, bind, Except.bind]
          cases evalGetVal (evalLeanExpr fnEnv env2 ea) (evalLeanExpr fnEnv env2 ei) <;>
            simp [evalLeanExpr_LEVar, env_set_self]
  | .PESlice a has_lo lo has_hi hi =>
    unfold PyExprNoTmpFrom at hno
    have ha := lower_expr_inv fnEnv a nt hnt hno.1
    unfold LowerExprInv at ha
    rcases hpa : lower_expr_spec a nt with ⟨nt1, sa, ea⟩
    rw [hpa] at ha
    rcases ha with ⟨ha_le, ha_no, ha_sem⟩
    have hnt1 : 0 ≤ nt1 := by omega
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpa]
    cases has_lo <;> cases has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte, Array.empty_append]
    · refine ⟨ha_le, by unfold LeanExprNoTmpFrom; exact ⟨ha_no, (fun h => by cases h), (fun h => by cases h)⟩, fun env => ⟨(ha_sem env).1, ?_⟩⟩
      have ha_ev := (ha_sem env).2
      conv => rhs; unfold evalPyExpr
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ha_ev ⊢
      cases h1 : execBindStmts fnEnv env sa.toList with
      | error err => rw [h1] at ha_ev; rw [← ha_ev]
      | ok env1 => rw [h1] at ha_ev; rw [← ha_ev]; dsimp only; simp only [evalLeanExpr_LEPySlice, Bool.false_eq_true, ↓reduceIte]
    · have hh := lower_expr_inv fnEnv hi nt1 hnt1 (pyExprNoTmpFrom_mono ha_le (hno.2.2 rfl))
      unfold LowerExprInv at hh
      rcases hph : lower_expr_spec hi nt1 with ⟨nt2, sh, eh⟩
      rw [hph] at hh
      rcases hh with ⟨hh_le, hh_no, hh_sem⟩
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; exact ⟨leanExprNoTmpFrom_mono hh_le ha_no, (fun h => by cases h), fun _ => hh_no⟩, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.toList_append, execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          exact agreeOutsideFrom_trans ha_le ((ha_sem env).1 env1 h1) ((hh_sem env1).1 env' hok)
      · simp only [Array.toList_append, execBindStmts_append, bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        have ha_ev := (ha_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at ha_ev
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error err => rw [h1] at ha_ev; rw [← ha_ev]
        | ok env1 =>
          rw [h1] at ha_ev; rw [← ha_ev]; dsimp only
          have hagree01 := (ha_sem env).1 env1 h1
          have hh_ev := (hh_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 hi (hno.2.2 rfl)).symm] at hh_ev
          simp only [bind, Except.bind, pure, Except.pure] at hh_ev
          cases h2 : execBindStmts fnEnv env1 sh.toList with
          | error err => rw [h2] at hh_ev; rw [← hh_ev]
          | ok env2 =>
            rw [h2] at hh_ev; rw [← hh_ev]; dsimp only
            have ha_stable := evalLeanExpr_agree fnEnv ((hh_sem env1).1 env2 h2) ea ha_no
            simp only [evalLeanExpr_LEPySlice, Bool.false_eq_true, ↓reduceIte, ha_stable]
    · have hl := lower_expr_inv fnEnv lo nt1 hnt1 (pyExprNoTmpFrom_mono ha_le (hno.2.1 rfl))
      unfold LowerExprInv at hl
      rcases hpl : lower_expr_spec lo nt1 with ⟨nt2, sl, el⟩
      rw [hpl] at hl
      rcases hl with ⟨hl_le, hl_no, hl_sem⟩
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; exact ⟨leanExprNoTmpFrom_mono hl_le ha_no, fun _ => hl_no, (fun h => by cases h)⟩, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.toList_append, execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          exact agreeOutsideFrom_trans ha_le ((ha_sem env).1 env1 h1) ((hl_sem env1).1 env' hok)
      · simp only [Array.toList_append, execBindStmts_append, bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        have ha_ev := (ha_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at ha_ev
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error err => rw [h1] at ha_ev; rw [← ha_ev]
        | ok env1 =>
          rw [h1] at ha_ev; rw [← ha_ev]; dsimp only
          have hagree01 := (ha_sem env).1 env1 h1
          have hl_ev := (hl_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 lo (hno.2.1 rfl)).symm] at hl_ev
          simp only [bind, Except.bind, pure, Except.pure] at hl_ev
          cases h2 : execBindStmts fnEnv env1 sl.toList with
          | error err => rw [h2] at hl_ev; rw [← hl_ev]
          | ok env2 =>
            rw [h2] at hl_ev; rw [← hl_ev]; dsimp only
            have ha_stable := evalLeanExpr_agree fnEnv ((hl_sem env1).1 env2 h2) ea ha_no
            simp only [evalLeanExpr_LEPySlice, Bool.false_eq_true, ↓reduceIte, ha_stable]
    · have hl := lower_expr_inv fnEnv lo nt1 hnt1 (pyExprNoTmpFrom_mono ha_le (hno.2.1 rfl))
      unfold LowerExprInv at hl
      rcases hpl : lower_expr_spec lo nt1 with ⟨nt2, sl, el⟩
      rw [hpl] at hl
      rcases hl with ⟨hl_le, hl_no, hl_sem⟩
      have hnt2 : 0 ≤ nt2 := by omega
      have hh := lower_expr_inv fnEnv hi nt2 hnt2 (pyExprNoTmpFrom_mono (by omega) (hno.2.2 rfl))
      unfold LowerExprInv at hh
      rcases hph : lower_expr_spec hi nt2 with ⟨nt3, sh, eh⟩
      rw [hph] at hh
      rcases hh with ⟨hh_le, hh_no, hh_sem⟩
      dsimp only
      refine ⟨by omega, by unfold LeanExprNoTmpFrom; exact ⟨leanExprNoTmpFrom_mono (by omega) ha_no, fun _ => leanExprNoTmpFrom_mono hh_le hl_no, fun _ => hh_no⟩, fun env => ?_⟩
      constructor
      · intro env' hok
        simp only [Array.toList_append, execBindStmts_append, bind, Except.bind] at hok
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error _ => rw [h1] at hok; cases hok
        | ok env1 =>
          rw [h1] at hok; dsimp only at hok
          cases h2 : execBindStmts fnEnv env1 sl.toList with
          | error _ => rw [h2] at hok; cases hok
          | ok env2 =>
            rw [h2] at hok; dsimp only at hok
            have h12 := agreeOutsideFrom_trans ha_le ((ha_sem env).1 env1 h1) ((hl_sem env1).1 env2 h2)
            exact agreeOutsideFrom_trans (by omega) h12 ((hh_sem env2).1 env' hok)
      · simp only [Array.toList_append, execBindStmts_append, bind, Except.bind, pure, Except.pure]
        conv => rhs; unfold evalPyExpr
        simp only [↓reduceIte, bind, Except.bind, pure, Except.pure]
        have ha_ev := (ha_sem env).2
        simp only [bind, Except.bind, pure, Except.pure] at ha_ev
        cases h1 : execBindStmts fnEnv env sa.toList with
        | error err => rw [h1] at ha_ev; rw [← ha_ev]
        | ok env1 =>
          rw [h1] at ha_ev; rw [← ha_ev]; dsimp only
          have hagree01 := (ha_sem env).1 env1 h1
          have hl_ev := (hl_sem env1).2
          rw [(evalPyExpr_agree fnEnv hagree01 lo (hno.2.1 rfl)).symm] at hl_ev
          simp only [bind, Except.bind, pure, Except.pure] at hl_ev
          cases h2 : execBindStmts fnEnv env1 sl.toList with
          | error err => rw [h2] at hl_ev; rw [← hl_ev]
          | ok env2 =>
            rw [h2] at hl_ev; rw [← hl_ev]; dsimp only
            have hagree12 := (hl_sem env1).1 env2 h2
            have hagree02 := agreeOutsideFrom_trans ha_le hagree01 hagree12
            have hh_ev := (hh_sem env2).2
            rw [(evalPyExpr_agree fnEnv hagree02 hi (hno.2.2 rfl)).symm] at hh_ev
            simp only [bind, Except.bind, pure, Except.pure] at hh_ev
            cases h3 : execBindStmts fnEnv env2 sh.toList with
            | error err => rw [h3] at hh_ev; rw [← hh_ev]
            | ok env3 =>
              rw [h3] at hh_ev; rw [← hh_ev]; dsimp only
              have hagree23 := (hh_sem env2).1 env3 h3
              have hagree13 := agreeOutsideFrom_trans hl_le hagree12 hagree23
              have ha_stable := evalLeanExpr_agree fnEnv hagree13 ea ha_no
              have hl_stable := evalLeanExpr_agree fnEnv hagree23 el hl_no
              simp only [evalLeanExpr_LEPySlice, ↓reduceIte, ha_stable, hl_stable]
  | .PELen a =>
    unfold PyExprNoTmpFrom at hno
    have ha := lower_expr_inv fnEnv a nt hnt hno
    unfold LowerExprInv at ha
    rcases hpa : lower_expr_spec a nt with ⟨nt1, sa, ea⟩
    rw [hpa] at ha
    rcases ha with ⟨ha_le, ha_no, ha_sem⟩
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, hpa]
    refine ⟨ha_le, by unfold LeanExprNoTmpFrom; exact ha_no, fun env => ⟨(ha_sem env).1, ?_⟩⟩
    have ha_ev := (ha_sem env).2
    conv => rhs; unfold evalPyExpr
    simp only [bind, Except.bind, pure, Except.pure] at ha_ev ⊢
    cases h1 : execBindStmts fnEnv env sa.toList with
    | error err => rw [h1] at ha_ev; rw [← ha_ev]
    | ok env1 => rw [h1] at ha_ev; rw [← ha_ev]; dsimp only; rw [evalLeanExpr_LESizeInt]
  | .PEList elems =>
    unfold PyExprNoTmpFrom at hno
    have hxs : ∀ x ∈ elems.toList, ∀ k, 0 ≤ k → PyExprNoTmpFrom k x → LowerExprInv fnEnv x k :=
      fun x hx k hk hno_x => lower_expr_inv fnEnv x k hk hno_x
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl elems (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    have hfirst := foldl_eval_list fnEnv elems.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      (fun _ => none) (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfirst.1, by unfold LeanExprNoTmpFrom; exact hfirst.2.1, fun env => ?_⟩
    have hfold := foldl_eval_list fnEnv elems.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      env (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfold.2.2.1, ?_⟩
    have hsem := hfold.2.2.2
    conv => rhs; unfold evalPyExpr
    simp only [execBindStmts, evalLeanList_nil, bind, Except.bind, pure, Except.pure] at hsem ⊢
    cases h1 : execBindStmts fnEnv env
        (elems.toList.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt, #[], #[])).2.1.toList with
    | error err => rw [h1] at hsem; rw [← hsem]
    | ok env' => rw [h1] at hsem; rw [← hsem]; dsimp only; rw [evalLeanExpr_LEArray]
  | .PECall fn args =>
    unfold PyExprNoTmpFrom at hno
    have hxs : ∀ x ∈ args.toList, ∀ k, 0 ≤ k → PyExprNoTmpFrom k x → LowerExprInv fnEnv x k :=
      fun x hx k hk hno_x => lower_expr_inv fnEnv x k hk hno_x
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    have hfirst := foldl_eval_list fnEnv args.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      (fun _ => none) (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfirst.1, by unfold LeanExprNoTmpFrom; exact hfirst.2.1, fun env => ?_⟩
    have hfold := foldl_eval_list fnEnv args.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      env (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfold.2.2.1, ?_⟩
    have hsem := hfold.2.2.2
    conv => rhs; unfold evalPyExpr
    simp only [execBindStmts, evalLeanList_nil, bind, Except.bind, pure, Except.pure] at hsem ⊢
    cases h1 : execBindStmts fnEnv env
        (args.toList.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt, #[], #[])).2.1.toList with
    | error err => rw [h1] at hsem; rw [← hsem]
    | ok env' => rw [h1] at hsem; rw [← hsem]; dsimp only; rw [evalLeanExpr_LECall]
  | .PEApply op args =>
    unfold PyExprNoTmpFrom at hno
    have hxs : ∀ x ∈ args.toList, ∀ k, 0 ≤ k → PyExprNoTmpFrom k x → LowerExprInv fnEnv x k :=
      fun x hx k hk hno_x => lower_expr_inv fnEnv x k hk hno_x
    unfold LowerExprInv lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have hloop := forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))
    rw [hloop]
    have hfirst := foldl_eval_list fnEnv args.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      (fun _ => none) (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfirst.1, by unfold LeanExprNoTmpFrom; exact hfirst.2.1, fun env => ?_⟩
    have hfold := foldl_eval_list fnEnv args.toList hxs nt hnt nt (Int.le_refl _) hno #[] #[] (by simp)
      env (fun _ h => by simp only [execBindStmts] at h; cases h; exact agreeOutsideFrom_refl _ _)
    refine ⟨hfold.2.2.1, ?_⟩
    have hsem := hfold.2.2.2
    conv => rhs; unfold evalPyExpr
    simp only [execBindStmts, evalLeanList_nil, bind, Except.bind, pure, Except.pure] at hsem ⊢
    cases h1 : execBindStmts fnEnv env
        (args.toList.foldl (fun (acc : Int × Array LeanStmt × Array LeanExpr) x =>
          let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2)) (nt, #[], #[])).2.1.toList with
    | error err => rw [h1] at hsem; rw [← hsem]
    | ok env' => rw [h1] at hsem; rw [← hsem]; dsimp only; rw [evalLeanExpr_LEApply]
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

/-- Theorem 3 (Big-Step Semantic Preservation): Executing the lifted `PyCompat` binds followed
by evaluating the lowered pure `LeanExpr` produces the exact same `Except PyError Val` (identical
values AND identical left-to-right `PyError` short-circuiting) as direct `PyExpr` evaluation. -/
theorem lower_expr_preserves_semantics (fnEnv : FnEnv) (e : PyExpr) (env : Env) (nt : Int)
    (hnt : 0 ≤ nt) (hno : PyExprNoTmpFrom nt e) :
    (do
      let env' ← execBindStmts fnEnv env (lower_expr_spec e nt).2.1.toList
      return evalLeanExpr fnEnv env' (lower_expr_spec e nt).2.2) =
    evalPyExpr fnEnv env e :=
  ((lower_expr_inv fnEnv e nt hnt hno).2.2 env).2

/-! ## Big-Step Statement & Function Semantics (Transpiler Slice 1) -/

/-- Map `PyErrKind` syntax into runtime `PyCompat.PyError`. -/
def evalErrKind : PyErrKind → PyError
  | .ErrIndex => PyError.indexError
  | .ErrZeroDiv => PyError.zeroDivisionError
  | .ErrValue => PyError.valueError
  | .ErrKey => PyError.keyError

/-- Big-step array element assignment using `PyCompat.pySet`. -/
def evalSetVal : Val → Val → Val → Except PyError Val
  | .vArray xs, .vInt idx, v => do
    let xs' ← pySet xs idx v
    return .vArray xs'
  | _, _, _ => .error PyError.valueError

/-- Big-step array `append` / `push`. -/
def evalPushVal : Val → Val → Val
  | .vArray xs, v => .vArray (xs.push v)
  | _, _ => .vNone

/-- Big-step outcome of executing a statement or statement block: normal continuation or `return`. -/
inductive StmtOutcome where
  | cont (env : Env)
  | ret (v : Val)

/-- Shared finite `for var in range(lo, hi)` big-step iterator (exact, fuel-free). -/
def execForLoop (step : Env → Except PyError StmtOutcome)
    (var : String) (cur : Int) : Nat → Env → Except PyError StmtOutcome
  | 0, env => .ok (.cont env)
  | n + 1, env => do
    match ← step (Env.set env var (.vInt cur)) with
    | .ret v => return .ret v
    | .cont env' => execForLoop step var (cur + 1) n env'

private def execForElements (step : Env → Except PyError StmtOutcome)
    (var : String) : List Val → Env → Except PyError StmtOutcome
  | [], env => .ok (.cont env)
  | x :: xs, env => do
    match ← step (Env.set env var x) with
    | .ret v => return .ret v
    | .cont env' => execForElements step var xs env'

private def runGuard (fnEnv : FnEnv) (env : Env) (prep : Array LeanStmt)
    (value : LeanExpr) : Except PyError Val := do
  let env' ← execBindStmts fnEnv env prep.toList
  return evalLeanExpr fnEnv env' value

private def rankOf : Except PyError Val → Nat
  | .ok (.vInt v) => v.toNat
  | _ => 0

/-- Executable semantics of a checked loop, recursing on its actual ranking function. An
invalid annotation has no compiled counterpart and is reported as an error on raw IR. -/
private def execMeasuredWhile (test : Env → Except PyError Val)
    (step : Env → Except PyError StmtOutcome) (rank : Env → Nat)
    (env : Env) : Except PyError StmtOutcome := do
  let cond ← test env
  if matchesBool cond true then
    match ← step env with
    | .ret v => return .ret v
    | .cont env' =>
      if _h : rank env' < rank env then
        execMeasuredWhile test step rank env'
      else
        .error .valueError
  else
    return .cont env
termination_by rank env

/-- Finite big-step derivations of ordinary while execution, including early exits. -/
private inductive WhileRuns (test : Env → Except PyError Val)
    (step : Env → Except PyError StmtOutcome) : Env → Except PyError StmtOutcome → Prop
  | stopped {e b} : test e = .ok b → matchesBool b true = false →
      WhileRuns test step e (.ok (.cont e))
  | testError {e err} : test e = .error err → WhileRuns test step e (.error err)
  | bodyError {e err} : test e = .ok (.vBool true) → step e = .error err →
      WhileRuns test step e (.error err)
  | returned {e v} : test e = .ok (.vBool true) → step e = .ok (.ret v) →
      WhileRuns test step e (.ok (.ret v))
  | repeated {e e' out} : test e = .ok (.vBool true) → step e = .ok (.cont e') →
      WhileRuns test step e' out → WhileRuns test step e out

private theorem execMeasuredWhile_finite (test : Env → Except PyError Val)
    (step : Env → Except PyError StmtOutcome) (rank : Env → Nat)
    (decreases : ∀ {e e'}, test e = .ok (.vBool true) → step e = .ok (.cont e') →
      rank e' < rank e) {env out} (run : WhileRuns test step env out) :
    execMeasuredWhile test step rank env = out := by
  induction run with
  | stopped h1 h2 =>
    unfold execMeasuredWhile
    simp [h1, h2, bind, Except.bind, pure, Except.pure]
  | testError h =>
    unfold execMeasuredWhile
    simp [h, bind, Except.bind]
  | bodyError h1 h2 =>
    unfold execMeasuredWhile
    simp [h1, h2, matchesBool, bind, Except.bind]
  | returned h1 h2 =>
    unfold execMeasuredWhile
    simp [h1, h2, matchesBool, bind, Except.bind, pure, Except.pure]
  | repeated h1 h2 _ ih =>
    unfold execMeasuredWhile
    simp [h1, h2, matchesBool, bind, Except.bind, decreases h1 h2, ih]

private abbrev Bindings := List (String × Val)

mutual
private def matchPattern (pat : PyPattern) (value : Val) : Option Bindings :=
  match pat, value with
  | .PatWildcard, _ => some []
  | .PatCapture name, v => some [(name, v)]
  | .PatAs sub name, v => (matchPattern sub v).map (fun bs => (name, v) :: bs)
  | .PatInt i, .vInt j => if i == j then some [] else none
  | .PatBool a, .vBool b => if a == b then some [] else none
  | .PatStr a, .vStr b => if a == b then some [] else none
  | .PatNone, .vNone => some []
  | .PatCtor ctor pats, .vRecord tag fields =>
    if ctor == tag then matchFields pats.toList fields.toList else none
  | .PatOr pats, v => matchAlternatives pats.toList v
  | _, _ => none
termination_by sizeOf pat
decreasing_by
  all_goals first
    | (simp +arith; done)
    | (have : sizeOf pats.toList < sizeOf pats := by cases pats; simp +arith
       simp +arith; omega)

private def matchFields (pats : List PyPattern) (vs : List Val) : Option Bindings :=
  match pats, vs with
  | [], [] => some []
  | pat :: rest, v :: more => do
    let here ← matchPattern pat v
    let there ← matchFields rest more
    return here ++ there
  | _, _ => none
termination_by sizeOf pats

private def matchAlternatives (pats : List PyPattern) (v : Val) : Option Bindings :=
  match pats with
  | [] => none
  | p :: ps =>
    match matchPattern p v with
    | none => matchAlternatives ps v
    | hit => hit
termination_by sizeOf pats
end

private def installBindings (env : Env) (bindings : Bindings) : Env :=
  bindings.foldl (fun e (x, v) => e.set x v) env

mutual
/-- Big-step evaluator for `PyStmt` matching CPython semantics (including RHS-first `arr[i] = v`). -/
def evalPyStmt (fnEnv : FnEnv) (env : Env) (s : PyStmt) : Except PyError StmtOutcome :=
  match s with
  | .PSLet name val => do
    let v ← evalPyExpr fnEnv env val
    return .cont (Env.set env name v)
  | .PSSet arr idx val => do
    -- CPython evaluates RHS `val` before subscript `idx` in `arr[idx] = val`.
    let v ← evalPyExpr fnEnv env val
    let i ← evalPyExpr fnEnv env idx
    let updated ← evalSetVal ((env arr).getD .vNone) i v
    return .cont (Env.set env arr updated)
  | .PSAppend arr val => do
    let v ← evalPyExpr fnEnv env val
    let updated := evalPushVal ((env arr).getD .vNone) v
    return .cont (Env.set env arr updated)
  | .PSIf cond tb eb => do
    let vc ← evalPyExpr fnEnv env cond
    match vc with
    | .vBool true => evalPyStmts fnEnv env tb.toList
    | _ => evalPyStmts fnEnv env eb.toList
  | .PSForRange var lo hi body => do
    let vlo ← evalPyExpr fnEnv env lo
    let vhi ← evalPyExpr fnEnv env hi
    match vlo, vhi with
    | .vInt l, .vInt h =>
      execForLoop (fun e => evalPyStmts fnEnv e body.toList) var l (h - l).toNat env
    | _, _ => return .cont env
  | .PSForElem var items body => do
    let values ← evalPyExpr fnEnv env items
    match values with
    | .vArray xs => execForElements (fun e => evalPyStmts fnEnv e body.toList) var xs.toList env
    | _ => .ok (.cont env)
  | .PSMatch subject arms => do
    let value ← evalPyExpr fnEnv env subject
    evalPyArms fnEnv env value arms.toList
  | .PSWhile cond measure body =>
    execMeasuredWhile (fun e => evalPyExpr fnEnv e cond)
      (fun e => evalPyStmts fnEnv e body.toList)
      (fun e => rankOf (evalPyExpr fnEnv e measure)) env
  | .PSReturn val => do
    let v ← evalPyExpr fnEnv env val
    return .ret v
  | .PSRaise err => .error (evalErrKind err)
termination_by sizeOf s
decreasing_by
  all_goals
    try (have h2 : sizeOf arms.toList < sizeOf arms := by cases arms; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf tb.toList < sizeOf tb := by cases tb; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf eb.toList < sizeOf eb := by cases eb; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
         simp +arith; omega)

/-- Sequential big-step evaluator for a `PyStmt` block (short-circuiting on `return` and `PyError`). -/
def evalPyStmts (fnEnv : FnEnv) (env : Env) (ss : List PyStmt) : Except PyError StmtOutcome :=
  match ss with
  | [] => .ok (.cont env)
  | s :: rest => do
    match ← evalPyStmt fnEnv env s with
    | .ret v => return .ret v
    | .cont env' => evalPyStmts fnEnv env' rest
termination_by sizeOf ss

private def evalPyArms (fnEnv : FnEnv) (env : Env) (value : Val)
    (arms : List (PyPattern × Array PyStmt)) : Except PyError StmtOutcome :=
  match arms with
  | [] => .ok (.cont env)
  | (pat, body) :: rest =>
    match matchPattern pat value with
    | none => evalPyArms fnEnv env value rest
    | some names => evalPyStmts fnEnv (installBindings env names) body.toList
termination_by sizeOf arms
decreasing_by
  all_goals first
    | (simp +arith; done)
    | (have : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)
end

/-- Execute any `LeanMonadicOp` inside a `LeanStmt` (`pyDiv`, `pyMod`, `pyGet`, or `pySet`). -/
def execStmtMonadicOp (fnEnv : FnEnv) (env : Env) : LeanMonadicOp → Except PyError Val
  | .MOPyDiv l r =>
    match evalLeanExpr fnEnv env l, evalLeanExpr fnEnv env r with
    | .vInt a, .vInt b => do let q ← pyDiv a b; return .vInt q
    | _, _ => .ok .vNone
  | .MOPyMod l r =>
    match evalLeanExpr fnEnv env l, evalLeanExpr fnEnv env r with
    | .vInt a, .vInt b => do let r' ← pyMod a b; return .vInt r'
    | _, _ => .ok .vNone
  | .MOPyGet a i => evalGetVal (evalLeanExpr fnEnv env a) (evalLeanExpr fnEnv env i)
  | .MOPySet arr i v =>
    evalSetVal ((env arr).getD .vNone) (evalLeanExpr fnEnv env i) (evalLeanExpr fnEnv env v)

mutual
/-- Big-step evaluator for target `LeanStmt` (all 7 statement constructors). -/
def evalLeanStmt (fnEnv : FnEnv) (env : Env) (s : LeanStmt) : Except PyError StmtOutcome :=
  match s with
  | .LSAssign name val =>
    .ok (.cont (Env.set env name (evalLeanExpr fnEnv env val)))
  | .LSBind target op => do
    let v ← execStmtMonadicOp fnEnv env op
    return .cont (Env.set env target v)
  | .LSPush arr val =>
    let updated := evalPushVal ((env arr).getD .vNone) (evalLeanExpr fnEnv env val)
    .ok (.cont (Env.set env arr updated))
  | .LSIf cond tb eb =>
    match evalLeanExpr fnEnv env cond with
    | .vBool true => evalLeanStmts fnEnv env tb.toList
    | _ => evalLeanStmts fnEnv env eb.toList
  | .LSBool target skipValue left rhs right =>
    let vl := evalLeanExpr fnEnv env left
    if matchesBool vl skipValue then
      .ok (.cont (Env.set env target vl))
    else do
      match ← evalLeanStmts fnEnv env rhs.toList with
      | .ret v => return .ret v
      | .cont env' =>
        let vr := evalLeanExpr fnEnv env' right
        return .cont (Env.set env' target (evalPureBinOp (boolOperator skipValue) vl vr))
  | .LSForRange var lo hi body =>
    match evalLeanExpr fnEnv env lo, evalLeanExpr fnEnv env hi with
    | .vInt l, .vInt h =>
      execForLoop (fun e => evalLeanStmts fnEnv e body.toList) var l (h - l).toNat env
    | _, _ => .ok (.cont env)
  | .LSForElem var items body =>
    match evalLeanExpr fnEnv env items with
    | .vArray xs => execForElements (fun e => evalLeanStmts fnEnv e body.toList) var xs.toList env
    | _ => .ok (.cont env)
  | .LSMatch subject arms => evalLeanArms fnEnv env (evalLeanExpr fnEnv env subject) arms.toList
  | .LSWhile checks cond ranks measure body =>
    execMeasuredWhile (fun e => runGuard fnEnv e checks cond)
      (fun e => evalLeanStmts fnEnv e body.toList)
      (fun e => rankOf (runGuard fnEnv e ranks measure)) env
  | .LSReturn val =>
    .ok (.ret (evalLeanExpr fnEnv env val))
  | .LSThrow err => .error (evalErrKind err)
termination_by sizeOf s
decreasing_by
  all_goals
    try (have h2 : sizeOf arms.toList < sizeOf arms := by cases arms; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf tb.toList < sizeOf tb := by cases tb; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf eb.toList < sizeOf eb := by cases eb; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf rhs.toList < sizeOf rhs := by cases rhs; simp +arith
         simp +arith; omega)
    try (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
         simp +arith; omega)

/-- Sequential big-step evaluator for a `LeanStmt` block. -/
def evalLeanStmts (fnEnv : FnEnv) (env : Env) (ss : List LeanStmt) : Except PyError StmtOutcome :=
  match ss with
  | [] => .ok (.cont env)
  | s :: rest => do
    match ← evalLeanStmt fnEnv env s with
    | .ret v => return .ret v
    | .cont env' => evalLeanStmts fnEnv env' rest
termination_by sizeOf ss

private def evalLeanArms (fnEnv : FnEnv) (env : Env) (value : Val)
    (arms : List (PyPattern × Array LeanStmt)) : Except PyError StmtOutcome :=
  match arms with
  | [] => .ok (.cont env)
  | (pat, body) :: rest =>
    match matchPattern pat value with
    | none => evalLeanArms fnEnv env value rest
    | some names => evalLeanStmts fnEnv (installBindings env names) body.toList
termination_by sizeOf arms
decreasing_by
  all_goals first
    | (simp +arith; done)
    | (have : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)
end

/-- Bind positional parameters in order onto an initial environment. -/
def bindParams (params : List String) (args : List Val) (env : Env) : Env :=
  match params, args with
  | p :: ps, a :: as => bindParams ps as (Env.set env p a)
  | _, _ => env

/-- Whole-function big-step semantics for `PyFunc`. -/
def evalPyFunc (fnEnv : FnEnv) (f : PyFunc) (args : List Val) : Except PyError Val :=
  let initEnv := bindParams (f.params.toList.map (·.name)) args (fun _ => none)
  match evalPyStmts fnEnv initEnv f.body.toList with
  | .error err => .error err
  | .ok (.ret v) => .ok v
  | .ok (.cont _) => .ok .vNone

/-- Whole-function big-step semantics for `LeanFunc`. -/
def evalLeanFunc (fnEnv : FnEnv) (f : LeanFunc) (args : List Val) : Except PyError Val :=
  let initEnv := bindParams (f.params.toList.map (·.name)) args (fun _ => none)
  match evalLeanStmts fnEnv initEnv f.body.toList with
  | .error err => .error err
  | .ok (.ret v) => .ok v
  | .ok (.cont _) => .ok .vNone

/-! ## Theorems 4 & 5: Statement and Function Big-Step Semantic Preservation -/

private def PatternNoTmpFrom (nt : Int) : PyPattern → Prop
  | .PatCapture x => ∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k
  | .PatAs pat x => PatternNoTmpFrom nt pat ∧ (∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k)
  | .PatCtor _ pats | .PatOr pats => ∀ p ∈ pats.toList, PatternNoTmpFrom nt p
  | _ => True
termination_by p => sizeOf p
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array]

/-- Source statement `s` references or assigns no compiler-reserved temp `_t<k>` (`k ≥ nt`). -/
def PyStmtNoTmpFrom (nt : Int) : PyStmt → Prop
  | .PSLet name val =>
    (∀ k : Int, nt ≤ k → name ≠ tmp_name_spec k) ∧ PyExprNoTmpFrom nt val
  | .PSSet arr idx val =>
    (∀ k : Int, nt ≤ k → arr ≠ tmp_name_spec k) ∧ PyExprNoTmpFrom nt idx ∧ PyExprNoTmpFrom nt val
  | .PSAppend arr val =>
    (∀ k : Int, nt ≤ k → arr ≠ tmp_name_spec k) ∧ PyExprNoTmpFrom nt val
  | .PSIf cond tb eb =>
    PyExprNoTmpFrom nt cond ∧
    (∀ s ∈ tb.toList, PyStmtNoTmpFrom nt s) ∧
    (∀ s ∈ eb.toList, PyStmtNoTmpFrom nt s)
  | .PSForRange var lo hi body =>
    (∀ k : Int, nt ≤ k → var ≠ tmp_name_spec k) ∧
    PyExprNoTmpFrom nt lo ∧ PyExprNoTmpFrom nt hi ∧
    (∀ s ∈ body.toList, PyStmtNoTmpFrom nt s)
  | .PSForElem var items body =>
    (∀ k : Int, nt ≤ k → var ≠ tmp_name_spec k) ∧ PyExprNoTmpFrom nt items ∧
    (∀ s ∈ body.toList, PyStmtNoTmpFrom nt s)
  | .PSMatch subject arms =>
    PyExprNoTmpFrom nt subject ∧
    (∀ arm ∈ arms.toList, PatternNoTmpFrom nt arm.1 ∧
      ∀ s ∈ arm.2.toList, PyStmtNoTmpFrom nt s)
  | .PSWhile cond measure body =>
    PyExprNoTmpFrom nt cond ∧ PyExprNoTmpFrom nt measure ∧
    (∀ s ∈ body.toList, PyStmtNoTmpFrom nt s)
  | .PSReturn val => PyExprNoTmpFrom nt val
  | .PSRaise _ => True
termination_by s => sizeOf s
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_arm, → sizeOf_mem_array]


/-- Two statement outcomes match: identical `PyError`, identical `ret v`, or `cont`
environments agreeing on every non-temp variable (`AgreeOutsideFrom nt`). -/
def StmtResultAgree (nt : Int) : Except PyError StmtOutcome → Except PyError StmtOutcome → Prop
  | .error e1, .error e2 => e1 = e2
  | .ok (.ret v1), .ok (.ret v2) => v1 = v2
  | .ok (.cont env1), .ok (.cont env2) => AgreeOutsideFrom nt env1 env2
  | _, _ => False

/-- Predicate characterizing bind statements emitted by `lower_expr_spec` (`pyDiv`/`pyMod`/`pyGet`). -/
private def IsExprBind : LeanStmt → Prop
  | .LSBind _ (.MOPyDiv _ _) => True
  | .LSBind _ (.MOPyMod _ _) => True
  | .LSBind _ (.MOPyGet _ _) => True
  | .LSBool _ _ _ rhs _ => ∀ s ∈ rhs.toList, IsExprBind s
  | _ => False
termination_by s => sizeOf s
decreasing_by
  have := sizeOf_mem_array ‹_›
  simp +arith at *
  omega

private theorem agreeOutsideFrom_mono {a b : Int} (hab : a ≤ b) {e1 e2 : Env}
    (h : AgreeOutsideFrom b e1 e2) : AgreeOutsideFrom a e1 e2 :=
  fun x hx => h x (fun k hk => hx k (by omega))

private theorem agreeOutsideFrom_set_both {nt : Int} {e1 e2 : Env}
    (h : AgreeOutsideFrom nt e1 e2) (x : String) (v : Val) :
    AgreeOutsideFrom nt (Env.set e1 x v) (Env.set e2 x v) := by
  intro y hy
  unfold Env.set
  split
  · rfl
  · exact h y hy

private theorem lower_expr_emits_expr_binds (e : PyExpr) (nt : Int) :
    ∀ s ∈ (lower_expr_spec e nt).2.1.toList, IsExprBind s := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold lower_expr_spec; simp [Id.run, id_pure_eq]
  | .PEBinOp op l r =>
    have hl := lower_expr_emits_expr_binds l nt
    have hr := lower_expr_emits_expr_binds r (lower_expr_spec l nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, Array.empty_append]
    cases op with
    | OpFloorDiv | OpMod =>
      intro s hs
      simp only [mem_push_toList, Array.toList_append, List.mem_append] at hs
      rcases hs with (hs | hs) | rfl
      · exact hl s hs
      · exact hr s hs
      · simp [IsExprBind]
    | OpAdd | OpSub | OpMul =>
      intro s hs
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hl s hs
      · exact hr s hs
    | OpAnd | OpOr =>
      simp only [lower_bool_binop_spec, Id.run, id_pure_eq, Array.empty_append]
      split
      · exact hl
      · intro s hs
        rw [mem_push_toList] at hs
        rcases hs with hs | rfl
        · exact hl s hs
        · simpa only [IsExprBind] using hr
  | .PEUnOp _ o | .PEAscribe o _ =>
    have ho := lower_expr_emits_expr_binds o nt
    unfold lower_expr_spec; simp only [Id.run, id_pure_eq]; exact ho
  | .PECmp _ l r =>
    have hl := lower_expr_emits_expr_binds l nt
    have hr := lower_expr_emits_expr_binds r (lower_expr_spec l nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, Array.empty_append, Array.toList_append, List.mem_append]
    intro s hs; rcases hs with hs | hs; exact hl s hs; exact hr s hs
  | .PEGet a i =>
    have ha := lower_expr_emits_expr_binds a nt
    have hi := lower_expr_emits_expr_binds i (lower_expr_spec a nt).1
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append]
    intro s hs; rcases hs with (hs | hs) | rfl
    · exact ha s hs
    · exact hi s hs
    · simp [IsExprBind]
  | .PESlice a has_lo lo has_hi hi =>
    have ha := lower_expr_emits_expr_binds a nt
    unfold lower_expr_spec
    cases has_lo <;> cases has_hi
    · simp only [Id.run, id_pure_eq, Bool.false_eq_true, ↓reduceIte, Array.empty_append]
      exact ha
    · have hh := lower_expr_emits_expr_binds hi (lower_expr_spec a nt).1
      simp only [Id.run, id_pure_eq, Bool.false_eq_true, ↓reduceIte, Array.empty_append,
        Array.toList_append, List.mem_append]
      intro s hs; rcases hs with hs | hs; exact ha s hs; exact hh s hs
    · have hl := lower_expr_emits_expr_binds lo (lower_expr_spec a nt).1
      simp only [Id.run, id_pure_eq, Bool.false_eq_true, ↓reduceIte, Array.empty_append,
        Array.toList_append, List.mem_append]
      intro s hs; rcases hs with hs | hs; exact ha s hs; exact hl s hs
    · have hl := lower_expr_emits_expr_binds lo (lower_expr_spec a nt).1
      have hh := lower_expr_emits_expr_binds hi (lower_expr_spec lo (lower_expr_spec a nt).1).1
      simp only [Id.run, id_pure_eq, ↓reduceIte, Array.empty_append,
        Array.toList_append, List.mem_append]
      intro s hs; rcases hs with (hs | hs) | hs; exact ha s hs; exact hl s hs; exact hh s hs
  | .PELen a =>
    have ha := lower_expr_emits_expr_binds a nt
    unfold lower_expr_spec; simp only [Id.run, id_pure_eq]; exact ha
  | .PEList elems =>
    have hxs : ∀ x ∈ elems.toList, ∀ k, ∀ s ∈ (lower_expr_spec x k).2.1.toList, IsExprBind s :=
      fun x _ k => lower_expr_emits_expr_binds x k
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    rw [forIn_id_foldl elems (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))]
    suffices ∀ (xs : List PyExpr) (acc : Int × Array LeanStmt × Array LeanExpr),
        (∀ x ∈ xs, ∀ k, ∀ s ∈ (lower_expr_spec x k).2.1.toList, IsExprBind s) →
        (∀ s ∈ acc.2.1.toList, IsExprBind s) →
        ∀ s ∈ (xs.foldl (fun a x => let p := lower_expr_spec x a.1; (p.1, a.2.1 ++ p.2.1, a.2.2.push p.2.2)) acc).2.1.toList,
          IsExprBind s by
      exact this elems.toList (nt, #[], #[]) hxs (by simp)
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons a t ih =>
      intro acc hall hacc
      apply ih _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      intro s hs
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hacc s hs
      · exact hall a (List.mem_cons_self ..) acc.1 s hs
  | .PECall _ args | .PEApply _ args =>
    have hxs : ∀ x ∈ args.toList, ∀ k, ∀ s ∈ (lower_expr_spec x k).2.1.toList, IsExprBind s :=
      fun x _ k => lower_expr_emits_expr_binds x k
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    rw [forIn_id_foldl args (nt, (#[] : Array LeanStmt), (#[] : Array LeanExpr))
      (fun x acc => let p := lower_expr_spec x acc.1; (p.1, acc.2.1 ++ p.2.1, acc.2.2.push p.2.2))]
    suffices ∀ (xs : List PyExpr) (acc : Int × Array LeanStmt × Array LeanExpr),
        (∀ x ∈ xs, ∀ k, ∀ s ∈ (lower_expr_spec x k).2.1.toList, IsExprBind s) →
        (∀ s ∈ acc.2.1.toList, IsExprBind s) →
        ∀ s ∈ (xs.foldl (fun a x => let p := lower_expr_spec x a.1; (p.1, a.2.1 ++ p.2.1, a.2.2.push p.2.2)) acc).2.1.toList,
          IsExprBind s by
      exact this args.toList (nt, #[], #[]) hxs (by simp)
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons a t ih =>
      intro acc hall hacc
      apply ih _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      intro s hs
      simp only [Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hacc s hs
      · exact hall a (List.mem_cons_self ..) acc.1 s hs
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

private theorem evalLeanStmts_nil (fnEnv : FnEnv) (env : Env) :
    evalLeanStmts fnEnv env [] = .ok (.cont env) := by
  unfold evalLeanStmts; rfl

private theorem evalLeanStmts_cons (fnEnv : FnEnv) (env : Env) (s : LeanStmt) (rest : List LeanStmt) :
    evalLeanStmts fnEnv env (s :: rest) = (do
      match ← evalLeanStmt fnEnv env s with
      | .ret v => return .ret v
      | .cont env' => evalLeanStmts fnEnv env' rest) := by
  conv => lhs; unfold evalLeanStmts

private theorem evalPyStmts_nil (fnEnv : FnEnv) (env : Env) :
    evalPyStmts fnEnv env [] = .ok (.cont env) := by
  unfold evalPyStmts; rfl

private theorem evalPyStmts_cons (fnEnv : FnEnv) (env : Env) (s : PyStmt) (rest : List PyStmt) :
    evalPyStmts fnEnv env (s :: rest) = (do
      match ← evalPyStmt fnEnv env s with
      | .ret v => return .ret v
      | .cont env' => evalPyStmts fnEnv env' rest) := by
  conv => lhs; unfold evalPyStmts

private theorem evalLeanStmts_append (fnEnv : FnEnv) (env : Env) (s1 s2 : List LeanStmt) :
    evalLeanStmts fnEnv env (s1 ++ s2) = (do
      match ← evalLeanStmts fnEnv env s1 with
      | .ret v => return .ret v
      | .cont env1 => evalLeanStmts fnEnv env1 s2) := by
  induction s1 generalizing env with
  | nil => simp [evalLeanStmts_nil, bind, Except.bind]
  | cons s t ih =>
    simp only [List.cons_append, evalLeanStmts_cons, bind, Except.bind]
    cases evalLeanStmt fnEnv env s with
    | error err => rfl
    | ok out =>
      cases out with
      | ret v => rfl
      | cont env' => exact ih env'

private theorem evalLeanStmts_of_execBindStmts (fnEnv : FnEnv) (env : Env) (ss : List LeanStmt)
    (h : ∀ s ∈ ss, IsExprBind s) :
    evalLeanStmts fnEnv env ss =
      match execBindStmts fnEnv env ss with
      | .error err => .error err
      | .ok env' => .ok (.cont env') := by
  match ss with
  | [] => simp [evalLeanStmts_nil, execBindStmts]
  | s :: t =>
    have hs := h s (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, IsExprBind x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    match s with
    | .LSBind target op =>
      have hop : execStmtMonadicOp fnEnv env op = execMonadicOp fnEnv env op := by
        cases op <;> first | rfl | simp [IsExprBind] at hs
      rw [evalLeanStmts_cons]
      unfold evalLeanStmt execBindStmts
      simp only [hop, bind, Except.bind, pure, Except.pure]
      cases execMonadicOp fnEnv env op with
      | error err => rfl
      | ok v => exact evalLeanStmts_of_execBindStmts fnEnv (Env.set env target v) t ht
    | .LSBool target skipValue left rhs right =>
      have hRhs : ∀ s ∈ rhs.toList, IsExprBind s := by simpa only [IsExprBind] using hs
      rw [evalLeanStmts_cons]
      unfold evalLeanStmt execBindStmts
      by_cases hskip : matchesBool (evalLeanExpr fnEnv env left) skipValue = true
      · simp only [hskip, ↓reduceIte, bind, Except.bind]
        exact evalLeanStmts_of_execBindStmts fnEnv _ t ht
      · simp only [hskip, bind, Except.bind, pure, Except.pure]
        rw [evalLeanStmts_of_execBindStmts fnEnv env rhs.toList hRhs]
        cases execBindStmts fnEnv env rhs.toList with
        | error err => rfl
        | ok env' => exact evalLeanStmts_of_execBindStmts fnEnv _ t ht
    | .LSAssign _ _ | .LSPush _ _ | .LSIf _ _ _ | .LSForRange _ _ _ _ | .LSForElem _ _ _ | .LSMatch _ _ | .LSWhile _ _ _ _ _ | .LSReturn _ | .LSThrow _ =>
      simp [IsExprBind] at hs
termination_by sizeOf ss
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have : sizeOf rhs.toList < sizeOf rhs := by cases rhs; simp +arith
       simp +arith; omega)


/-- Bridge lemma connecting `lower_expr_inv` (`execBindStmts`) directly to `evalLeanStmts`
under `AgreeOutsideFrom 0 envP envL`. -/
private theorem evalLeanStmts_lower_expr (fnEnv : FnEnv) (e : PyExpr) (nt : Int) (hnt : 0 ≤ nt)
    (hno : PyExprNoTmpFrom 0 e) {envP envL : Env} (hagree : AgreeOutsideFrom 0 envP envL) :
    let res := lower_expr_spec e nt
    nt ≤ res.1 ∧
    LeanExprNoTmpFrom res.1 res.2.2 ∧
    (match evalPyExpr fnEnv envP e with
     | .error err => evalLeanStmts fnEnv envL res.2.1.toList = .error err
     | .ok v =>
       ∃ env1, evalLeanStmts fnEnv envL res.2.1.toList = .ok (.cont env1) ∧
         AgreeOutsideFrom nt envL env1 ∧
         AgreeOutsideFrom 0 envP env1 ∧
         evalLeanExpr fnEnv env1 res.2.2 = v) := by
  have hno_nt : PyExprNoTmpFrom nt e := pyExprNoTmpFrom_mono hnt hno
  have hinv := lower_expr_inv fnEnv e nt hnt hno_nt
  unfold LowerExprInv at hinv
  rcases hinv with ⟨hle, hlno, hsem⟩
  have hbridge := evalLeanStmts_of_execBindStmts fnEnv envL (lower_expr_spec e nt).2.1.toList
    (lower_expr_emits_expr_binds e nt)
  have heq_py : evalPyExpr fnEnv envP e = evalPyExpr fnEnv envL e :=
    evalPyExpr_agree fnEnv hagree e hno
  refine ⟨hle, hlno, ?_⟩
  rw [heq_py, hbridge]
  have hsemL := (hsem envL).2
  simp only [bind, Except.bind, pure, Except.pure] at hsemL
  cases hb : execBindStmts fnEnv envL (lower_expr_spec e nt).2.1.toList with
  | error err =>
    rw [hb] at hsemL
    rw [← hsemL]
  | ok env1 =>
    rw [hb] at hsemL
    rw [← hsemL]
    have hL1 : AgreeOutsideFrom nt envL env1 := (hsem envL).1 env1 hb
    have hP1 : AgreeOutsideFrom 0 envP env1 := agreeOutsideFrom_trans hnt hagree hL1
    exact ⟨env1, rfl, hL1, hP1, rfl⟩

private theorem evalLeanStmts_singleton (fnEnv : FnEnv) (env : Env) (s : LeanStmt) :
    evalLeanStmts fnEnv env [s] = evalLeanStmt fnEnv env s := by
  rw [evalLeanStmts_cons]
  cases evalLeanStmt fnEnv env s with
  | error e => rfl
  | ok o =>
    cases o with
    | ret v => rfl
    | cont env' => exact evalLeanStmts_nil fnEnv env'

private theorem stmtResultAgree_ok_error_false {nt : Int} {o : StmtOutcome} {e : PyError}
    (h : StmtResultAgree nt (.ok o) (.error e)) : False := by
  cases o <;> exact h

private theorem execForLoop_congr {stepP stepL : Env → Except PyError StmtOutcome}
    (hstep : ∀ eP eL, AgreeOutsideFrom 0 eP eL → StmtResultAgree 0 (stepP eP) (stepL eL))
    (var : String) (cur : Int) (n : Nat) :
    ∀ {eP eL : Env}, AgreeOutsideFrom 0 eP eL →
      StmtResultAgree 0 (execForLoop stepP var cur n eP) (execForLoop stepL var cur n eL) := by
  induction n generalizing cur with
  | zero =>
    intro eP eL hagree
    exact hagree
  | succ k ih =>
    intro eP eL hagree
    unfold execForLoop
    simp only [bind, Except.bind]
    have h1 := hstep (Env.set eP var (.vInt cur)) (Env.set eL var (.vInt cur))
      (agreeOutsideFrom_set_both hagree var (.vInt cur))
    cases hp : stepP (Env.set eP var (.vInt cur)) with
    | error errP =>
      rw [hp] at h1
      cases hl : stepL (Env.set eL var (.vInt cur)) with
      | error errL => rw [hl] at h1; exact h1
      | ok outL => rw [hl] at h1; exact False.elim h1
    | ok outP =>
      rw [hp] at h1
      cases hl : stepL (Env.set eL var (.vInt cur)) with
      | error errL => rw [hl] at h1; exact False.elim (stmtResultAgree_ok_error_false h1)
      | ok outL =>
        rw [hl] at h1
        cases outP with
        | ret vP =>
          cases outL with
          | ret vL => exact h1
          | cont _ => exact False.elim h1
        | cont envP' =>
          cases outL with
          | ret _ => exact False.elim h1
          | cont envL' => exact ih (cur + 1) h1

private theorem execForElements_congr {stepP stepL : Env → Except PyError StmtOutcome}
    (hstep : ∀ {eP eL}, AgreeOutsideFrom 0 eP eL → StmtResultAgree 0 (stepP eP) (stepL eL))
    (var : String) (values : List Val) {envP envL} (h : AgreeOutsideFrom 0 envP envL) :
    StmtResultAgree 0 (execForElements stepP var values envP)
      (execForElements stepL var values envL) := by
  induction values generalizing envP envL with
  | nil => exact h
  | cons v rest ih =>
    have hs := hstep (agreeOutsideFrom_set_both h var v)
    simp only [execForElements, bind, Except.bind]
    cases hp : stepP (envP.set var v) <;> cases hl : stepL (envL.set var v) <;> rw [hp, hl] at hs
    · exact hs
    · exact False.elim hs
    · exact False.elim (stmtResultAgree_ok_error_false hs)
    · rename_i op ol
      cases op <;> cases ol
      · exact ih hs
      · exact False.elim hs
      · exact False.elim hs
      · exact hs

private theorem execMeasuredWhile_congr
    {testP testL : Env → Except PyError Val} {stepP stepL : Env → Except PyError StmtOutcome}
    {rankP rankL : Env → Nat}
    (htest : ∀ {p l}, AgreeOutsideFrom 0 p l → testP p = testL l)
    (hstep : ∀ {p l}, AgreeOutsideFrom 0 p l → StmtResultAgree 0 (stepP p) (stepL l))
    (hrank : ∀ {p l}, AgreeOutsideFrom 0 p l → rankP p = rankL l)
    {p l : Env} (h : AgreeOutsideFrom 0 p l) :
    StmtResultAgree 0 (execMeasuredWhile testP stepP rankP p)
      (execMeasuredWhile testL stepL rankL l) := by
  unfold execMeasuredWhile
  rw [← htest h]
  simp only [bind, Except.bind]
  cases htestP : testP p with
  | error err => rfl
  | ok val =>
    dsimp only
    by_cases hcond : matchesBool val true = true
    · simp only [hcond, ↓reduceIte]
      have hs := hstep h
      cases hp : stepP p <;> cases hl : stepL l <;> rw [hp, hl] at hs
      · exact hs
      · exact False.elim hs
      · exact False.elim (stmtResultAgree_ok_error_false hs)
      · rename_i op ol
        cases op <;> cases ol
        · dsimp only
          rw [← hrank h, ← hrank hs]
          rename_i p' l'
          by_cases hlt : rankP p' < rankP p
          · simp only [hlt, ↓reduceDIte]
            exact execMeasuredWhile_congr htest hstep hrank hs
          · simp only [hlt, ↓reduceDIte]
            rfl
        · exact False.elim hs
        · exact False.elim hs
        · exact hs
    · simp only [hcond, pure, Except.pure]
      exact h
termination_by rankP p

private theorem runLoweredGuard (fnEnv : FnEnv) (e : PyExpr) (nt : Int) (hnt : 0 ≤ nt)
    (hno : PyExprNoTmpFrom 0 e) {envP envL : Env} (h : AgreeOutsideFrom 0 envP envL) :
    runGuard fnEnv envL (lower_expr_spec e nt).2.1 (lower_expr_spec e nt).2.2 =
      evalPyExpr fnEnv envP e := by
  rw [evalPyExpr_agree fnEnv h e hno]
  exact lower_expr_preserves_semantics fnEnv e envL nt hnt (pyExprNoTmpFrom_mono hnt hno)

private theorem installBindings_agree {envP envL : Env}
    (h : AgreeOutsideFrom 0 envP envL) (bindings : Bindings) :
    AgreeOutsideFrom 0 (installBindings envP bindings) (installBindings envL bindings) := by
  induction bindings generalizing envP envL with
  | nil => exact h
  | cons a rest ih =>
    exact ih (agreeOutsideFrom_set_both h a.1 a.2)

private def ArmPreserves (fnEnv : FnEnv) (a : PyArm) (b : LeanArm) : Prop :=
  a.1 = b.1 ∧ ∀ envP envL, AgreeOutsideFrom 0 envP envL →
    StmtResultAgree 0 (evalPyStmts fnEnv envP a.2.toList) (evalLeanStmts fnEnv envL b.2.toList)

private def ArmsPreserve (fnEnv : FnEnv) : List PyArm → List LeanArm → Prop
  | [], [] => True
  | a :: as, b :: bs => ArmPreserves fnEnv a b ∧ ArmsPreserve fnEnv as bs
  | _, _ => False

private theorem ArmsPreserve.snoc {fnEnv : FnEnv} {as : List PyArm} {bs : List LeanArm}
    {a : PyArm} {b : LeanArm} (h : ArmsPreserve fnEnv as bs) (hab : ArmPreserves fnEnv a b) :
    ArmsPreserve fnEnv (as ++ [a]) (bs ++ [b]) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨hab, trivial⟩
    | cons => exact False.elim h
  | cons a' as ih =>
    cases bs with
    | nil => exact False.elim h
    | cons b' bs => exact ⟨h.1, ih h.2⟩

private theorem evalArms_congr (fnEnv : FnEnv) (as : List PyArm) (bs : List LeanArm)
    (value : Val) (h : ArmsPreserve fnEnv as bs) {envP envL : Env}
    (henv : AgreeOutsideFrom 0 envP envL) :
    StmtResultAgree 0 (evalPyArms fnEnv envP value as) (evalLeanArms fnEnv envL value bs) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      unfold evalPyArms evalLeanArms
      exact henv
    | cons => exact False.elim h
  | cons a as ih =>
    cases bs with
    | nil => exact False.elim h
    | cons b bs =>
      have hab := h.1
      rcases a with ⟨patP, bodyP⟩
      rcases b with ⟨patL, bodyL⟩
      obtain ⟨heq, hstep⟩ := hab
      dsimp only at heq
      subst patL
      unfold evalPyArms evalLeanArms
      cases matchPattern patP value with
      | none => exact ih bs h.2
      | some bindings => exact hstep _ _ (installBindings_agree henv bindings)

/-- Inductive invariant for statement lowering (`lower_stmt_spec`). -/
private def LowerStmtInv (fnEnv : FnEnv) (s : PyStmt) (nt : Int) : Prop :=
  let res := lower_stmt_spec s nt
  nt ≤ res.1 ∧
  ∀ envP envL : Env, AgreeOutsideFrom 0 envP envL →
    StmtResultAgree 0 (evalPyStmt fnEnv envP s) (evalLeanStmts fnEnv envL res.2.toList)

/-- Sequential fold lemma for `for s in stmts: nt, st = lower_stmt(s, nt); out.extend(st)`. -/
private theorem foldl_lower_stmts (fnEnv : FnEnv) (ss : List PyStmt)
    (hss : ∀ s ∈ ss, ∀ nt, 0 ≤ nt → PyStmtNoTmpFrom 0 s → LowerStmtInv fnEnv s nt)
    (hno : ∀ s ∈ ss, PyStmtNoTmpFrom 0 s)
    (nt0 : Int) (hnt0 : 0 ≤ nt0) (acc0 : Array LeanStmt) :
    let res := ss.foldl (fun (a : Int × Array LeanStmt) s =>
      let p := lower_stmt_spec s a.1; (p.1, a.2 ++ p.2)) (nt0, acc0)
    nt0 ≤ res.1 ∧
    ∀ envP envL envL1 : Env,
      evalLeanStmts fnEnv envL acc0.toList = .ok (.cont envL1) →
      AgreeOutsideFrom 0 envP envL1 →
      StmtResultAgree 0 (evalPyStmts fnEnv envP ss) (evalLeanStmts fnEnv envL res.2.toList) := by
  induction ss generalizing nt0 acc0 with
  | nil =>
    refine ⟨Int.le_refl _, ?_⟩
    intro envP envL envL1 hacc hagree
    simp only [List.foldl_nil, evalPyStmts_nil, hacc]
    exact hagree
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hs_no : PyStmtNoTmpFrom 0 s := hno s (List.mem_cons_self ..)
    have hrest_no : ∀ x ∈ rest, PyStmtNoTmpFrom 0 x := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    have hs := hss s (List.mem_cons_self ..) nt0 hnt0 hs_no
    unfold LowerStmtInv at hs
    rcases hps : lower_stmt_spec s nt0 with ⟨nt1, ls⟩
    rw [hps] at hs
    rcases hs with ⟨hs_le, hs_sem⟩
    dsimp only
    have hnt1 : 0 ≤ nt1 := by omega
    have hrec := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx)) hrest_no nt1 hnt1 (acc0 ++ ls)
    refine ⟨Int.le_trans hs_le hrec.1, ?_⟩
    intro envP envL envL1 hacc hagree
    have hstep := hs_sem envP envL1 hagree
    have happ : evalLeanStmts fnEnv envL (acc0 ++ ls).toList = evalLeanStmts fnEnv envL1 ls.toList := by
      rw [Array.toList_append, evalLeanStmts_append, hacc]; rfl
    rw [evalPyStmts_cons]
    simp only [bind, Except.bind]
    cases hp : evalPyStmt fnEnv envP s with
    | error errP =>
      rw [hp] at hstep
      cases hl : evalLeanStmts fnEnv envL1 ls.toList with
      | error errL =>
        rw [hl] at hstep
        have hfold_err : ∀ (xs : List PyStmt) (ntk : Int) (acck : Array LeanStmt),
            evalLeanStmts fnEnv envL acck.toList = .error errL →
            evalLeanStmts fnEnv envL
              (xs.foldl (fun (a : Int × Array LeanStmt) x =>
                let p := lower_stmt_spec x a.1; (p.1, a.2 ++ p.2)) (ntk, acck)).2.toList = .error errL := by
          intro xs
          induction xs with
          | nil => intro _ _ he; exact he
          | cons y ys ihy =>
            intro ntk acck he
            simp only [List.foldl_cons]
            apply ihy
            rw [Array.toList_append, evalLeanStmts_append, he]; rfl
        rw [hfold_err rest nt1 (acc0 ++ ls) (by rw [happ, hl])]
        exact hstep
      | ok _ => rw [hl] at hstep; exact False.elim hstep
    | ok outP =>
      rw [hp] at hstep
      cases hl : evalLeanStmts fnEnv envL1 ls.toList with
      | error _ => rw [hl] at hstep; exact False.elim (stmtResultAgree_ok_error_false hstep)
      | ok outL =>
        rw [hl] at hstep
        cases outP with
        | ret vP =>
          cases outL with
          | ret vL =>
            have hfold_ret : ∀ (xs : List PyStmt) (ntk : Int) (acck : Array LeanStmt),
                evalLeanStmts fnEnv envL acck.toList = .ok (.ret vL) →
                evalLeanStmts fnEnv envL
                  (xs.foldl (fun (a : Int × Array LeanStmt) x =>
                    let p := lower_stmt_spec x a.1; (p.1, a.2 ++ p.2)) (ntk, acck)).2.toList = .ok (.ret vL) := by
              intro xs
              induction xs with
              | nil => intro _ _ hr; exact hr
              | cons y ys ihy =>
                intro ntk acck hr
                simp only [List.foldl_cons]
                apply ihy
                rw [Array.toList_append, evalLeanStmts_append, hr]; rfl
            rw [hfold_ret rest nt1 (acc0 ++ ls) (by rw [happ, hl])]
            exact hstep
          | cont _ => exact False.elim hstep
        | cont envP' =>
          cases outL with
          | ret _ => exact False.elim hstep
          | cont envL' =>
            exact hrec.2 envP' envL envL' (by rw [happ, hl]) hstep

private theorem foldl_lower_arms (fnEnv : FnEnv) (arms : List PyArm)
    (hss : ∀ a ∈ arms, ∀ s ∈ a.2.toList, ∀ nt, 0 ≤ nt →
      PyStmtNoTmpFrom 0 s → LowerStmtInv fnEnv s nt)
    (hno : ∀ a ∈ arms, ∀ s ∈ a.2.toList, PyStmtNoTmpFrom 0 s)
    (nt : Int) (hnt : 0 ≤ nt) (acc : Array LeanArm) (prior : List PyArm)
    (hacc : ArmsPreserve fnEnv prior acc.toList) :
    let res := arms.foldl lowerArm (nt, acc)
    nt ≤ res.1 ∧ ArmsPreserve fnEnv (prior ++ arms) res.2.toList := by
  induction arms generalizing nt acc prior with
  | nil => exact ⟨Int.le_refl _, by simpa using hacc⟩
  | cons a rest ih =>
    let p := lowerBlock a.2 nt
    have hpa := foldl_lower_stmts fnEnv a.2.toList (hss a (List.mem_cons_self ..))
      (hno a (List.mem_cons_self ..)) nt hnt #[]
    have hmono : nt ≤ p.1 := hpa.1
    let a' : LeanArm := (a.1, p.2)
    have hArm : ArmPreserves fnEnv a a' := ⟨rfl, fun eP eL he =>
      hpa.2 eP eL eL (evalLeanStmts_nil fnEnv eL) he⟩
    have hacc' : ArmsPreserve fnEnv (prior ++ [a]) (acc.push a').toList := by
      rw [Array.toList_push]
      exact hacc.snoc hArm
    have hres := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx))
      (fun x hx => hno x (List.mem_cons_of_mem _ hx)) p.1 (by omega)
      (acc.push a') (prior ++ [a]) hacc'
    exact ⟨Int.le_trans hmono hres.1, by simpa [List.append_assoc, lowerArm, p, a'] using hres.2⟩

/-- Main structural induction establishing big-step preservation for all 7 `PyStmt` constructors. -/
private theorem lower_stmt_inv (fnEnv : FnEnv) (s : PyStmt) (nt : Int) (hnt : 0 ≤ nt)
    (hno : PyStmtNoTmpFrom 0 s) : LowerStmtInv fnEnv s nt := by
  match s with
  | .PSLet name val =>
    unfold PyStmtNoTmpFrom at hno
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, Array.empty_append]
    have hv0 := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2 (agreeOutsideFrom_refl 0 (fun _ => none))
    refine ⟨hv0.1, ?_⟩
    intro envP envL hagree
    have hv := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2 hagree
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind, pure, Except.pure]
    cases hp : evalPyExpr fnEnv envP val with
    | error err =>
      rw [hp] at hv
      rw [hv.2.2]; rfl
    | ok v =>
      rw [hp] at hv
      rcases hv.2.2 with ⟨env1, hst1, _, hP1, hev1⟩
      rw [hst1]
      simp only [evalLeanStmts_singleton, evalLeanStmt, hev1]
      exact agreeOutsideFrom_set_both hP1 name v
  | .PSSet arr idx val =>
    unfold PyStmtNoTmpFrom at hno
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, Array.empty_append]
    rcases hpv : lower_expr_spec val nt with ⟨nt1, sv, ev⟩
    have hv0 := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2.2 (agreeOutsideFrom_refl 0 (fun _ => none))
    rw [hpv] at hv0
    have hnt1 : 0 ≤ nt1 := by omega
    have hi0 := evalLeanStmts_lower_expr fnEnv idx nt1 hnt1 hno.2.1 (agreeOutsideFrom_refl 0 (fun _ => none))
    rcases hpi : lower_expr_spec idx nt1 with ⟨nt2, si, ei⟩
    rw [hpi] at hi0
    refine ⟨by omega, ?_⟩
    intro envP envL hagree
    have hv := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2.2 hagree
    rw [hpv] at hv
    simp only [Array.toList_push, Array.toList_append, evalLeanStmts_append, bind, Except.bind]
    unfold evalPyStmt
    simp only [bind, Except.bind, pure, Except.pure]
    cases hpyv : evalPyExpr fnEnv envP val with
    | error err =>
      rw [hpyv] at hv
      rw [hv.2.2]; rfl
    | ok v =>
      rw [hpyv] at hv
      rcases hv.2.2 with ⟨env1, hst1, _, hP1, hev1⟩
      rw [hst1]; dsimp only
      have hi := evalLeanStmts_lower_expr fnEnv idx nt1 hnt1 hno.2.1 hP1
      rw [hpi] at hi
      cases hpyi : evalPyExpr fnEnv envP idx with
      | error err =>
        rw [hpyi] at hi
        rw [hi.2.2]; rfl
      | ok i =>
        rw [hpyi] at hi
        rcases hi.2.2 with ⟨env2, hst2, h12, hP2, hei2⟩
        rw [hst2]; dsimp only
        have hev2 : evalLeanExpr fnEnv env2 ev = v := by
          rw [← evalLeanExpr_agree fnEnv h12 ev hv.2.1, hev1]
        have harr : env2 arr = envP arr := (hP2 arr hno.1).symm
        simp only [evalLeanStmts_cons, evalLeanStmts_nil, evalLeanStmt, execStmtMonadicOp,
          hev2, hei2, harr, bind, Except.bind, pure, Except.pure]
        cases evalSetVal ((envP arr).getD Val.vNone) i v with
        | error err => rfl
        | ok updated => exact agreeOutsideFrom_set_both hP2 arr updated
  | .PSAppend arr val =>
    unfold PyStmtNoTmpFrom at hno
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, Array.empty_append]
    have hv0 := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2 (agreeOutsideFrom_refl 0 (fun _ => none))
    refine ⟨hv0.1, ?_⟩
    intro envP envL hagree
    have hv := evalLeanStmts_lower_expr fnEnv val nt hnt hno.2 hagree
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind, pure, Except.pure]
    cases hpyv : evalPyExpr fnEnv envP val with
    | error err =>
      rw [hpyv] at hv
      rw [hv.2.2]; rfl
    | ok v =>
      rw [hpyv] at hv
      rcases hv.2.2 with ⟨env1, hst1, _, hP1, hev1⟩
      rw [hst1]
      have harr : env1 arr = envP arr := (hP1 arr hno.1).symm
      simp only [evalLeanStmts_singleton, evalLeanStmt, hev1, harr]
      exact agreeOutsideFrom_set_both hP1 arr (evalPushVal ((envP arr).getD Val.vNone) v)
  | .PSIf cond tb eb =>
    unfold PyStmtNoTmpFrom at hno
    have htb_ih : ∀ x ∈ tb.toList, ∀ k, 0 ≤ k → PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun x _ k hk hx => lower_stmt_inv fnEnv x k hk hx
    have heb_ih : ∀ x ∈ eb.toList, ∀ k, 0 ≤ k → PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun x _ k hk hx => lower_stmt_inv fnEnv x k hk hx
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, Array.empty_append]
    rcases hpc : lower_expr_spec cond nt with ⟨nt1, sc, ec⟩
    have hc0 := evalLeanStmts_lower_expr fnEnv cond nt hnt hno.1 (agreeOutsideFrom_refl 0 (fun _ => none))
    rw [hpc] at hc0
    have hnt1 : 0 ≤ nt1 := by omega
    rw [forIn_id_foldl tb (nt1, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))]
    have hft := foldl_lower_stmts fnEnv tb.toList htb_ih hno.2.1 nt1 hnt1 #[]
    rcases htb_res : tb.toList.foldl (fun (a : Int × Array LeanStmt) x =>
      let p := lower_stmt_spec x a.1; (p.1, a.2 ++ p.2)) (nt1, #[]) with ⟨nt2, ltb⟩
    rw [htb_res] at hft
    have hnt2 : 0 ≤ nt2 := by omega
    rw [forIn_id_foldl eb (nt2, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))]
    have hfe := foldl_lower_stmts fnEnv eb.toList heb_ih hno.2.2 nt2 hnt2 #[]
    rcases heb_res : eb.toList.foldl (fun (a : Int × Array LeanStmt) x =>
      let p := lower_stmt_spec x a.1; (p.1, a.2 ++ p.2)) (nt2, #[]) with ⟨nt3, leb⟩
    rw [heb_res] at hfe
    dsimp only
    refine ⟨by omega, ?_⟩
    intro envP envL hagree
    have hc := evalLeanStmts_lower_expr fnEnv cond nt hnt hno.1 hagree
    rw [hpc] at hc
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind]
    cases hpyc : evalPyExpr fnEnv envP cond with
    | error err =>
      rw [hpyc] at hc
      rw [hc.2.2]; rfl
    | ok vc =>
      rw [hpyc] at hc
      rcases hc.2.2 with ⟨env1, hst1, _, hP1, hec1⟩
      rw [hst1]; dsimp only
      rw [evalLeanStmts_singleton]
      unfold evalLeanStmt
      rw [hec1]
      cases vc with
      | vBool b =>
        cases b with
        | true => exact hft.2 envP env1 env1 (evalLeanStmts_nil fnEnv env1) hP1
        | false => exact hfe.2 envP env1 env1 (evalLeanStmts_nil fnEnv env1) hP1
      | vInt _ | vStr _ | vNone | vArray _ | vTuple _ | vRecord _ _ | vSome _ | vUnit =>
        exact hfe.2 envP env1 env1 (evalLeanStmts_nil fnEnv env1) hP1
  | .PSForRange var lo hi body =>
    unfold PyStmtNoTmpFrom at hno
    have hb_ih : ∀ x ∈ body.toList, ∀ k, 0 ≤ k → PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun x _ k hk hx => lower_stmt_inv fnEnv x k hk hx
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, Array.empty_append]
    rcases hplo : lower_expr_spec lo nt with ⟨nt1, slo, elo⟩
    have hlo0 := evalLeanStmts_lower_expr fnEnv lo nt hnt hno.2.1 (agreeOutsideFrom_refl 0 (fun _ => none))
    rw [hplo] at hlo0
    have hnt1 : 0 ≤ nt1 := by omega
    rcases hphi : lower_expr_spec hi nt1 with ⟨nt2, shi, ehi⟩
    have hhi0 := evalLeanStmts_lower_expr fnEnv hi nt1 hnt1 hno.2.2.1 (agreeOutsideFrom_refl 0 (fun _ => none))
    rw [hphi] at hhi0
    have hnt2 : 0 ≤ nt2 := by omega
    rw [forIn_id_foldl body (nt2, (#[] : Array LeanStmt))
      (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))]
    have hfb := foldl_lower_stmts fnEnv body.toList hb_ih hno.2.2.2 nt2 hnt2 #[]
    rcases hb_res : body.toList.foldl (fun (a : Int × Array LeanStmt) x =>
      let p := lower_stmt_spec x a.1; (p.1, a.2 ++ p.2)) (nt2, #[]) with ⟨nt3, lbody⟩
    rw [hb_res] at hfb
    dsimp only
    refine ⟨by omega, ?_⟩
    intro envP envL hagree
    have hlo := evalLeanStmts_lower_expr fnEnv lo nt hnt hno.2.1 hagree
    rw [hplo] at hlo
    simp only [Array.toList_push, Array.toList_append, evalLeanStmts_append, bind, Except.bind]
    unfold evalPyStmt
    simp only [bind, Except.bind, pure, Except.pure]
    cases hpylo : evalPyExpr fnEnv envP lo with
    | error err =>
      rw [hpylo] at hlo
      rw [hlo.2.2]; rfl
    | ok vlo =>
      rw [hpylo] at hlo
      rcases hlo.2.2 with ⟨env1, hst1, _, hP1, helo1⟩
      rw [hst1]; dsimp only
      have hhi := evalLeanStmts_lower_expr fnEnv hi nt1 hnt1 hno.2.2.1 hP1
      rw [hphi] at hhi
      cases hpyhi : evalPyExpr fnEnv envP hi with
      | error err =>
        rw [hpyhi] at hhi
        rw [hhi.2.2]; rfl
      | ok vhi =>
        rw [hpyhi] at hhi
        rcases hhi.2.2 with ⟨env2, hst2, h12, hP2, hehi2⟩
        rw [hst2]; dsimp only
        have helo2 : evalLeanExpr fnEnv env2 elo = vlo := by
          rw [← evalLeanExpr_agree fnEnv h12 elo hlo.2.1, helo1]
        rw [evalLeanStmts_singleton]
        unfold evalLeanStmt
        rw [helo2, hehi2]
        cases vlo with
        | vInt l =>
          cases vhi with
          | vInt h =>
            exact execForLoop_congr
              (fun eP eL hag => hfb.2 eP eL eL (evalLeanStmts_nil fnEnv eL) hag)
              var l (h - l).toNat hP2
          | vBool _ | vStr _ | vNone | vArray _ | vTuple _ | vRecord _ _ | vSome _ | vUnit => exact hP2
        | vBool _ | vStr _ | vNone | vArray _ | vTuple _ | vRecord _ _ | vSome _ | vUnit => exact hP2
  | .PSForElem var items body =>
    unfold PyStmtNoTmpFrom at hno
    have hb_ih : ∀ x ∈ body.toList, ∀ k, 0 ≤ k →
        PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun x hx k hk hn => lower_stmt_inv fnEnv x k hk hn
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, Array.empty_append, forIn_id_foldl]
    let r := lower_expr_spec items nt
    have hv0 := evalLeanStmts_lower_expr fnEnv items nt hnt hno.2.1
      (agreeOutsideFrom_refl 0 (fun _ => none))
    have hnt1 : 0 ≤ r.1 := by have := hv0.1; dsimp [r]; omega
    have hb := foldl_lower_stmts fnEnv body.toList hb_ih hno.2.2 r.1 hnt1 #[]
    refine ⟨Int.le_trans hv0.1 hb.1, ?_⟩
    intro envP envL h
    have hv := evalLeanStmts_lower_expr fnEnv items nt hnt hno.2.1 h
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind]
    cases he : evalPyExpr fnEnv envP items with
    | error err =>
      rw [he] at hv
      rw [hv.2.2]
      rfl
    | ok value =>
      rw [he] at hv
      rcases hv.2.2 with ⟨e, heval, _, hagree, hvalue⟩
      rw [heval]
      change StmtResultAgree 0 _ (evalLeanStmts fnEnv e [_])
      rw [evalLeanStmts_singleton]
      unfold evalLeanStmt
      rw [hvalue]
      cases value with
      | vArray xs =>
        exact execForElements_congr
          (fun {eP eL} h' => hb.2 eP eL eL (evalLeanStmts_nil fnEnv eL) h') var xs.toList hagree
      | vInt _ | vBool _ | vStr _ | vNone | vTuple _ | vRecord _ _ | vSome _ | vUnit =>
        exact hagree
  | .PSMatch subject arms =>
    unfold PyStmtNoTmpFrom at hno
    have ha_ih : ∀ a ∈ arms.toList, ∀ x ∈ a.2.toList, ∀ k, 0 ≤ k →
        PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun a ha x hx k hk hn => lower_stmt_inv fnEnv x k hk hn
    unfold LowerStmtInv
    rw [lowerStmtMatch_eq]
    dsimp only
    let r := lower_expr_spec subject nt
    have hv0 := evalLeanStmts_lower_expr fnEnv subject nt hnt hno.1
      (agreeOutsideFrom_refl 0 (fun _ => none))
    have hnt1 : 0 ≤ r.1 := by have := hv0.1; dsimp [r]; omega
    have ha := foldl_lower_arms fnEnv arms.toList ha_ih (fun a h => (hno.2 a h).2)
      r.1 hnt1 #[] [] trivial
    refine ⟨Int.le_trans hv0.1 ha.1, ?_⟩
    intro envP envL h
    have hv := evalLeanStmts_lower_expr fnEnv subject nt hnt hno.1 h
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind]
    cases he : evalPyExpr fnEnv envP subject with
    | error err =>
      rw [he] at hv
      rw [hv.2.2]
      rfl
    | ok value =>
      rw [he] at hv
      rcases hv.2.2 with ⟨e, heval, _, hagree, hvalue⟩
      rw [heval]
      change StmtResultAgree 0 _ (evalLeanStmts fnEnv e [_])
      rw [evalLeanStmts_singleton]
      unfold evalLeanStmt
      rw [hvalue]
      exact evalArms_congr fnEnv arms.toList _ value ha.2 hagree
  | .PSWhile cond measure body =>
    unfold PyStmtNoTmpFrom at hno
    let c := lower_expr_spec cond nt
    let m := lower_expr_spec measure c.1
    have hc := lower_expr_inv fnEnv cond nt hnt (pyExprNoTmpFrom_mono hnt hno.1)
    have hnt1 : 0 ≤ c.1 := by have := hc.1; dsimp [c]; omega
    have hm := lower_expr_inv fnEnv measure c.1 hnt1 (pyExprNoTmpFrom_mono hnt1 hno.2.1)
    have hnt2 : 0 ≤ m.1 := by have := hm.1; dsimp [m]; omega
    have hbd : ∀ x ∈ body.toList, ∀ k, 0 ≤ k →
        PyStmtNoTmpFrom 0 x → LowerStmtInv fnEnv x k :=
      fun x hx k hk hn => lower_stmt_inv fnEnv x k hk hn
    have hb := foldl_lower_stmts fnEnv body.toList hbd hno.2.2 m.1 hnt2 #[]
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, id_bind_eq, forIn_id_foldl]
    refine ⟨Int.le_trans hc.1 (Int.le_trans hm.1 hb.1), ?_⟩
    intro envP envL h
    rw [evalLeanStmts_singleton]
    unfold evalPyStmt evalLeanStmt
    exact execMeasuredWhile_congr
      (fun he => (runLoweredGuard fnEnv cond nt hnt hno.1 he).symm)
      (fun {p l} he => hb.2 p l l (evalLeanStmts_nil fnEnv l) he)
      (fun he => congrArg rankOf (runLoweredGuard fnEnv measure c.1 hnt1 hno.2.1 he).symm) h
  | .PSReturn val =>
    unfold PyStmtNoTmpFrom at hno
    unfold LowerStmtInv lower_stmt_spec
    simp only [Id.run, id_pure_eq, Array.empty_append]
    have hv0 := evalLeanStmts_lower_expr fnEnv val nt hnt hno (agreeOutsideFrom_refl 0 (fun _ => none))
    refine ⟨hv0.1, ?_⟩
    intro envP envL hagree
    have hv := evalLeanStmts_lower_expr fnEnv val nt hnt hno hagree
    rw [Array.toList_push, evalLeanStmts_append]
    unfold evalPyStmt
    simp only [bind, Except.bind, pure, Except.pure]
    cases hpyv : evalPyExpr fnEnv envP val with
    | error err =>
      rw [hpyv] at hv
      rw [hv.2.2]; rfl
    | ok v =>
      rw [hpyv] at hv
      rcases hv.2.2 with ⟨env1, hst1, _, _, hev1⟩
      rw [hst1]
      simp only [evalLeanStmts_singleton, evalLeanStmt, hev1]
      rfl
  | .PSRaise err =>
    unfold LowerStmtInv lower_stmt_spec
    refine ⟨Int.le_refl _, ?_⟩
    intro envP envL _
    have hsing : (#[LeanStmt.LSThrow err]).toList = [LeanStmt.LSThrow err] := rfl
    simp only [Id.run, id_pure_eq, hsing, evalLeanStmts_singleton, evalLeanStmt, evalPyStmt]
    rfl
termination_by sizeOf s
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]

/-- Theorem 4 (Statement Big-Step Semantic Preservation): Lowering any `PyStmt`
(`PSLet`, `PSSet`, `PSAppend`, `PSIf`, `PSForRange`, `PSReturn`, `PSRaise`) preserves
exact `PyError`s, `return` values, and non-temp environment state. -/
theorem lower_stmt_preserves_semantics (fnEnv : FnEnv) (s : PyStmt) (nt : Int) (hnt : 0 ≤ nt)
    (hno : PyStmtNoTmpFrom 0 s) {envP envL : Env} (hagree : AgreeOutsideFrom 0 envP envL) :
    StmtResultAgree 0 (evalPyStmt fnEnv envP s)
      (evalLeanStmts fnEnv envL (lower_stmt_spec s nt).2.toList) :=
  (lower_stmt_inv fnEnv s nt hnt hno).2 envP envL hagree

/-- Theorem 4b (Statement Block Big-Step Semantic Preservation). -/
theorem lower_stmts_preserves_semantics (fnEnv : FnEnv) (ss : Array PyStmt) (nt : Int)
    (hnt : 0 ≤ nt) (hno : ∀ s ∈ ss.toList, PyStmtNoTmpFrom 0 s)
    {envP envL : Env} (hagree : AgreeOutsideFrom 0 envP envL) :
    StmtResultAgree 0 (evalPyStmts fnEnv envP ss.toList)
      (evalLeanStmts fnEnv envL (lower_stmts_spec ss nt).2.toList) := by
  unfold lower_stmts_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  rw [forIn_id_foldl ss (nt, (#[] : Array LeanStmt))
    (fun s acc => let p := lower_stmt_spec s acc.1; (p.1, acc.2 ++ p.2))]
  have hfold := foldl_lower_stmts fnEnv ss.toList
    (fun s _ k hk hx => lower_stmt_inv fnEnv s k hk hx) hno nt hnt #[]
  exact hfold.2 envP envL envL (evalLeanStmts_nil fnEnv envL) hagree

private theorem transpile_func_param_names (f : PyFunc) :
    (transpile_func_spec f).params.toList.map (·.name) = f.params.toList.map (·.name) := by
  have hparams : (transpile_func_spec f).params =
      forIn (m := Id) f.params #[] (fun p acc =>
        ForInStep.yield (acc.push (LeanParam.mk p.name (lower_type_spec p.ty)))) := by
    unfold transpile_func_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    split <;> rfl
  rw [hparams, forIn_id_foldl]
  suffices ∀ (ps : List PyParam) (acc : Array LeanParam),
      (ps.foldl (fun a p => a.push (LeanParam.mk p.name (lower_type_spec p.ty))) acc).toList.map (·.name) =
        acc.toList.map (·.name) ++ ps.map (·.name) by
    rw [this f.params.toList #[]]
    simp
  intro ps
  induction ps with
  | nil => intro acc; simp
  | cons p rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, Array.toList_push, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- Theorem 5 (Whole-Function Big-Step Semantic Preservation): Executing the lowered `LeanFunc`
produced by `transpile_func_spec f` returns the EXACT same `Except PyError Val` (identical
return values AND identical `PyError` short-circuiting) as executing `f` under `PyIR` semantics. -/
theorem transpile_func_preserves_semantics (fnEnv : FnEnv) (f : PyFunc) (args : List Val)
    (hno : ∀ s ∈ f.body.toList, PyStmtNoTmpFrom 0 s) :
    evalLeanFunc fnEnv (transpile_func_spec f) args = evalPyFunc fnEnv f args := by
  unfold evalLeanFunc evalPyFunc
  rw [transpile_func_param_names f]
  have hbody : (transpile_func_spec f).body = (lower_stmts_spec f.body 0).2 := by
    unfold transpile_func_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    split <;> rfl
  rw [hbody]
  dsimp only
  let initEnv := bindParams (f.params.toList.map (·.name)) args (fun _ => none)
  change
    (match evalLeanStmts fnEnv initEnv (lower_stmts_spec f.body 0).2.toList with
     | Except.error err => Except.error err
     | Except.ok (StmtOutcome.ret v) => Except.ok v
     | Except.ok (StmtOutcome.cont _) => Except.ok Val.vNone) =
    (match evalPyStmts fnEnv initEnv f.body.toList with
     | Except.error err => Except.error err
     | Except.ok (StmtOutcome.ret v) => Except.ok v
     | Except.ok (StmtOutcome.cont _) => Except.ok Val.vNone)
  have hsem := lower_stmts_preserves_semantics fnEnv f.body 0 (Int.le_refl 0) hno
    (agreeOutsideFrom_refl 0 initEnv)
  cases hp : evalPyStmts fnEnv initEnv f.body.toList with
  | error errP =>
    rw [hp] at hsem
    cases hl : evalLeanStmts fnEnv initEnv (lower_stmts_spec f.body 0).2.toList with
    | error errL => rw [hl] at hsem; exact congrArg Except.error hsem.symm
    | ok _ => rw [hl] at hsem; exact False.elim hsem
  | ok outP =>
    rw [hp] at hsem
    cases hl : evalLeanStmts fnEnv initEnv (lower_stmts_spec f.body 0).2.toList with
    | error _ => rw [hl] at hsem; exact False.elim (stmtResultAgree_ok_error_false hsem)
    | ok outL =>
      rw [hl] at hsem
      cases outP with
      | ret vP =>
        cases outL with
        | ret vL => exact congrArg Except.ok hsem.symm
        | cont _ => exact False.elim hsem
      | cont _ =>
        cases outL with
        | ret _ => exact False.elim hsem
        | cont _ => rfl

end Benchmarks.TranspilerProof
