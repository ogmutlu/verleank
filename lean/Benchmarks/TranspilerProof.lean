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
  | .LEUnOp _ o => LeanExprNoRawDivMod o
  | .LECmp _ l r => LeanExprNoRawDivMod l ∧ LeanExprNoRawDivMod r
  | .LEPySlice a _ lo _ hi => LeanExprNoRawDivMod a ∧ LeanExprNoRawDivMod lo ∧ LeanExprNoRawDivMod hi
  | .LESizeInt a => LeanExprNoRawDivMod a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoRawDivMod x
  | .LECall _ args => ∀ x ∈ args.toList, LeanExprNoRawDivMod x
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
  | .LSForRange _ lo hi body =>
      LeanExprNoRawDivMod lo ∧ LeanExprNoRawDivMod hi ∧
      (∀ s ∈ body.toList, LeanStmtNoRawDivMod s)
  | .LSReturn v => LeanExprNoRawDivMod v
  | .LSThrow _ => True
termination_by s => sizeOf s
decreasing_by
  all_goals
    have := sizeOf_mem_array ‹_›
    simp +arith at *
    omega

def LeanFuncNoRawDivMod (f : LeanFunc) : Prop :=
  ∀ s ∈ f.body.toList, LeanStmtNoRawDivMod s

def LeanModuleNoRawDivMod (m : LeanModule) : Prop :=
  ∀ f ∈ m.funcs.toList, LeanFuncNoRawDivMod f

/-- Expression uses zero `PyCompat` constructs (no `LEPySlice`, no `OpFloorDiv`/`OpMod`). -/
def LeanExprNoPyCompat : LeanExpr → Prop
  | .LEInt _ | .LEBool _ | .LEStr _ | .LENone | .LEVar _ => True
  | .LEBinOp op l r =>
      op ≠ PyBinOp.OpFloorDiv ∧ op ≠ PyBinOp.OpMod ∧ LeanExprNoPyCompat l ∧ LeanExprNoPyCompat r
  | .LEUnOp _ o => LeanExprNoPyCompat o
  | .LECmp _ l r => LeanExprNoPyCompat l ∧ LeanExprNoPyCompat r
  | .LEPySlice _ _ _ _ _ => False
  | .LESizeInt a => LeanExprNoPyCompat a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoPyCompat x
  | .LECall _ args => ∀ x ∈ args.toList, LeanExprNoPyCompat x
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
  | .LSForRange _ lo hi body =>
      LeanExprNoPyCompat lo ∧ LeanExprNoPyCompat hi ∧
      (∀ s ∈ body.toList, LeanStmtNoPyCompat s)
  | .LSReturn v => LeanExprNoPyCompat v
  | .LSThrow _ => False
termination_by s => sizeOf s
decreasing_by
  all_goals
    have := sizeOf_mem_array ‹_›
    simp +arith at *
    omega

def LeanTypeNoExcept : LeanType → Prop
  | .LTExcept _ => False
  | .LTArray e => LeanTypeNoExcept e
  | .LTOption e => LeanTypeNoExcept e
  | _ => True

def LeanFuncNoPyCompat (f : LeanFunc) : Prop :=
  f.is_fallible = false ∧
  LeanTypeNoExcept f.ret_ty ∧
  ∀ s ∈ f.body.toList, LeanStmtNoPyCompat s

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
    | OpAdd | OpSub | OpMul | OpAnd | OpOr =>
      refine ⟨fun s hs => ?_, by unfold LeanExprNoRawDivMod; exact ⟨(fun h => by cases h), (fun h => by cases h), ihl.2, ihr.2⟩⟩
      simp only [Array.empty_append, Array.toList_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihl.1 s hs
      · exact ihr.1 s hs
  | .PEUnOp op o =>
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
  | .PECall fn args =>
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

private theorem foldl_lower_stmt_no_raw_divmod (xs : List PyStmt)
    (hxs : ∀ st ∈ xs, ∀ nt, ∀ s ∈ (lower_stmt_spec st nt).2.toList, LeanStmtNoRawDivMod s)
    (nt0 : Int) (acc0 : Array LeanStmt)
    (hacc0 : ∀ s ∈ acc0.toList, LeanStmtNoRawDivMod s) :
    let res := xs.foldl (fun (acc : Int × Array LeanStmt) st =>
      let p := lower_stmt_spec st acc.1
      (p.1, acc.2 ++ p.2)) (nt0, acc0)
    ∀ s ∈ res.2.toList, LeanStmtNoRawDivMod s := by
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
    have hi := lower_expr_no_raw_divmod idx nt
    have hv := lower_expr_no_raw_divmod val (lower_expr_spec idx nt).1
    unfold lower_stmt_spec
    intro s hs
    simp only [Id.run, id_pure_eq, Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | rfl
    · exact hi.1 s hs
    · exact hv.1 s hs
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
    have hresT := foldl_lower_stmt_no_raw_divmod tb.toList htb (lower_expr_spec cond nt).1 #[] (by simp)
    have hresE := foldl_lower_stmt_no_raw_divmod eb.toList heb resT.1 #[] (by simp)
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
    have hresB := foldl_lower_stmt_no_raw_divmod body.toList hbd
      (lower_expr_spec hi (lower_expr_spec lo nt).1).1 #[] (by simp)
    intro s hs
    simp only [Array.empty_append, mem_push_toList, Array.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | rfl
    · exact hlo.1 s hs
    · exact hhi.1 s hs
    · unfold LeanStmtNoRawDivMod; exact ⟨hlo.2, hhi.2, hresB⟩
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
    have := sizeOf_mem_array ‹_›
    simp +arith at *
    omega

theorem transpile_func_no_raw_divmod (f : PyFunc) :
    LeanFuncNoRawDivMod (transpile_func_spec f) := by
  unfold LeanFuncNoRawDivMod transpile_func_spec lower_stmts_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  have hl := forIn_id_foldl f.body ((0 : Int), (#[] : Array LeanStmt))
    (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
  rw [hl]
  exact foldl_lower_stmt_no_raw_divmod f.body.toList (fun st _ k => lower_stmt_no_raw_divmod st k) 0 #[] (by simp)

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
  | .PEUnOp _ o =>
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
  | .PECall fn args =>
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
termination_by sizeOf st
decreasing_by
  all_goals
    have := sizeOf_mem_array ‹_›
    simp +arith at *
    omega

theorem lower_type_no_except (t : PyType) : LeanTypeNoExcept (lower_type_spec t) := by
  induction t with
  | PTInt | PTBool | PTStr | PTUnit | PTNamed _ =>
    unfold lower_type_spec; simp [Id.run, id_pure_eq, LeanTypeNoExcept]
  | PTList elem ih | PTOption elem ih =>
    unfold lower_type_spec; simpa [Id.run, id_pure_eq, id_bind_eq, LeanTypeNoExcept] using ih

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
      simp [ihl.1, ihl.2, ihr.1, ihr.2]
  | .PEUnOp _ o =>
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
  | .PECall fn args =>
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
      unfold LeanExprNoPyCompat
      exact ⟨(fun h => by cases h), (fun h => by cases h), ihl.2, ihr.2⟩
  | .PEUnOp _ o =>
    conv at h => lhs; unfold expr_uses_pycompat_spec
    have iho := lower_expr_no_pycompat o nt h
    unfold lower_expr_spec; simpa [Id.run, id_pure_eq, id_bind_eq, LeanExprNoPyCompat] using iho.2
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
  | .PECall fn args =>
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

private theorem foldl_lower_stmt_no_pycompat (xs : List PyStmt)
    (hxs : ∀ st ∈ xs, ∀ nt, ∀ s ∈ (lower_stmt_spec st nt).2.toList, LeanStmtNoPyCompat s)
    (nt0 : Int) (acc0 : Array LeanStmt)
    (hacc0 : ∀ s ∈ acc0.toList, LeanStmtNoPyCompat s) :
    let res := xs.foldl (fun (acc : Int × Array LeanStmt) st =>
      let p := lower_stmt_spec st acc.1
      (p.1, acc.2 ++ p.2)) (nt0, acc0)
    ∀ s ∈ res.2.toList, LeanStmtNoPyCompat s := by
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
    have hresT := foldl_lower_stmt_no_pycompat tb.toList htb' (lower_expr_spec cond nt).1 #[] (by simp)
    have hresE := foldl_lower_stmt_no_pycompat eb.toList heb' resT.1 #[] (by simp)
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
    have hresB := foldl_lower_stmt_no_pycompat body.toList hbd'
      (lower_expr_spec hi (lower_expr_spec lo nt).1).1 #[] (by simp)
    intro s hs
    simp only [hlo'.1, hhi'.1, Array.empty_append, mem_push_toList] at hs
    rcases hs with hs | rfl
    · cases hs
    · unfold LeanStmtNoPyCompat; exact ⟨hlo'.2, hhi'.2, hresB⟩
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
    have := sizeOf_mem_array ‹_›
    simp +arith at *
    omega

theorem transpile_func_boundary_sound (f : PyFunc) (h : func_uses_pycompat_spec f = false) :
    LeanFuncNoPyCompat (transpile_func_spec f) := by
  conv at h => lhs; unfold func_uses_pycompat_spec
  simp only [Id.run, id_pure_eq, id_bind_eq] at h
  have h1 := forIn_bool_or f.body stmt_uses_pycompat_spec false
  rw [h1, foldl_or_eq_false] at h
  have hfall : func_is_fallible_spec f = false := by
    conv => lhs; unfold func_is_fallible_spec
    simp only [Id.run, id_pure_eq, id_bind_eq]
    have h2 := forIn_bool_or f.body stmt_is_fallible_spec false
    rw [h2, foldl_or_eq_false]
    exact ⟨rfl, fun s hs => stmt_is_fallible_of_no_pycompat s (h.2 s hs)⟩
  unfold LeanFuncNoPyCompat transpile_func_spec lower_stmts_spec
  simp only [Id.run, id_pure_eq, id_bind_eq]
  rw [hfall]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hl := forIn_id_foldl f.body ((0 : Int), (#[] : Array LeanStmt))
    (fun x acc => let p := lower_stmt_spec x acc.1; (p.1, acc.2 ++ p.2))
  rw [hl]
  refine ⟨trivial, lower_type_no_except f.ret_ty, ?_⟩
  exact foldl_lower_stmt_no_pycompat f.body.toList
    (fun st hst k => lower_stmt_no_pycompat st k (h.2 st hst)) 0 #[] (by simp)

/-- Theorem 2: Pure `PyModule`s never set `imports_pycompat` nor emit any `PyCompat` constructs. -/
theorem transpile_module_boundary_sound (m : PyModule)
    (hpure : module_uses_pycompat_spec m = false) :
    (transpile_module_spec m).imports_pycompat = false ∧
    ∀ f ∈ (transpile_module_spec m).funcs.toList, LeanFuncNoPyCompat f := by
  have hfuncs : ∀ f ∈ m.funcs.toList, func_uses_pycompat_spec f = false := by
    conv at hpure => lhs; unfold module_uses_pycompat_spec
    simp only [Id.run, id_pure_eq, id_bind_eq] at hpure
    have hb := forIn_bool_or m.funcs func_uses_pycompat_spec false
    rw [hb, foldl_or_eq_false] at hpure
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
  deriving Repr, BEq

abbrev Env := String → Option Val
abbrev FnEnv := String → Array Val → Val

def Env.set (env : Env) (x : String) (v : Val) : Env :=
  fun y => if y == x then some v else env y

def evalPureBinOp : PyBinOp → Val → Val → Val
  | .OpAdd, .vInt a, .vInt b => .vInt (a + b)
  | .OpAdd, .vStr a, .vStr b => .vStr (a ++ b)
  | .OpSub, .vInt a, .vInt b => .vInt (a - b)
  | .OpMul, .vInt a, .vInt b => .vInt (a * b)
  | .OpAnd, .vBool a, .vBool b => .vBool (a && b)
  | .OpOr, .vBool a, .vBool b => .vBool (a || b)
  | _, _, _ => .vNone

def evalPyBinOp : PyBinOp → Val → Val → Except PyError Val
  | .OpFloorDiv, .vInt a, .vInt b => do let q ← pyDiv a b; return .vInt q
  | .OpMod, .vInt a, .vInt b => do let r ← pyMod a b; return .vInt r
  | op, v1, v2 => .ok (evalPureBinOp op v1 v2)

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
    let v2 ← evalPyExpr fnEnv env r
    evalPyBinOp op v1 v2
  | .PEUnOp op o => do
    let v ← evalPyExpr fnEnv env o
    return evalUnOp op v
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
  | .LECmp op l r => evalCmpOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r)
  | .LEPySlice a has_lo lo has_hi hi =>
    let va := evalLeanExpr fnEnv env a
    let vlo := if has_lo then some (evalLeanExpr fnEnv env lo) else none
    let vhi := if has_hi then some (evalLeanExpr fnEnv env hi) else none
    evalSliceVal va vlo vhi
  | .LESizeInt a => evalLenVal (evalLeanExpr fnEnv env a)
  | .LEArray elems => .vArray (evalLeanList fnEnv env elems.toList #[])
  | .LECall fn args => fnEnv fn (evalLeanList fnEnv env args.toList #[])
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

/-- Execute a lifted sequence of `LSBind` statements in left-to-right order. -/
def execBindStmts (fnEnv : FnEnv) (env : Env) : List LeanStmt → Except PyError Env
  | [] => .ok env
  | .LSBind target op :: rest => do
    let v ← execMonadicOp fnEnv env op
    execBindStmts fnEnv (Env.set env target v) rest
  | _ :: _ => .error PyError.valueError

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
    | LSAssign _ _ | LSPush _ _ | LSIf _ _ _ | LSForRange _ _ _ _ | LSReturn _ | LSThrow _ =>
      rfl

/-! ## Hygiene predicates & environment frame lemmas -/

/-- Source expression `e` references no compiler-reserved temp name `_t<k>` with `k ≥ nt`. -/
def PyExprNoTmpFrom (nt : Int) : PyExpr → Prop
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone => True
  | .PEVar x => ∀ k : Int, nt ≤ k → x ≠ tmp_name_spec k
  | .PEBinOp _ l r => PyExprNoTmpFrom nt l ∧ PyExprNoTmpFrom nt r
  | .PEUnOp _ o => PyExprNoTmpFrom nt o
  | .PECmp _ l r => PyExprNoTmpFrom nt l ∧ PyExprNoTmpFrom nt r
  | .PEGet a i => PyExprNoTmpFrom nt a ∧ PyExprNoTmpFrom nt i
  | .PESlice a has_lo lo has_hi hi =>
      PyExprNoTmpFrom nt a ∧
      (has_lo = true → PyExprNoTmpFrom nt lo) ∧
      (has_hi = true → PyExprNoTmpFrom nt hi)
  | .PELen a => PyExprNoTmpFrom nt a
  | .PEList elems => ∀ x ∈ elems.toList, PyExprNoTmpFrom nt x
  | .PECall _ args => ∀ x ∈ args.toList, PyExprNoTmpFrom nt x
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
  | .LEUnOp _ o => LeanExprNoTmpFrom nt o
  | .LECmp _ l r => LeanExprNoTmpFrom nt l ∧ LeanExprNoTmpFrom nt r
  | .LEPySlice a has_lo lo has_hi hi =>
      LeanExprNoTmpFrom nt a ∧
      (has_lo = true → LeanExprNoTmpFrom nt lo) ∧
      (has_hi = true → LeanExprNoTmpFrom nt hi)
  | .LESizeInt a => LeanExprNoTmpFrom nt a
  | .LEArray elems => ∀ x ∈ elems.toList, LeanExprNoTmpFrom nt x
  | .LECall _ args => ∀ x ∈ args.toList, LeanExprNoTmpFrom nt x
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
  | .PEUnOp _ o =>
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
  | .PECall _ args =>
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
  | .LEUnOp _ o =>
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
  | .LECall _ args =>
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
  | .PEUnOp op o =>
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
  | .PECall fn args =>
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
  | .LEUnOp op o =>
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
  | .LECall fn args =>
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
            simp only [execBindStmts, execMonadicOp, evalPyBinOp, hl_stable, bind, Except.bind]
            cases evalLeanExpr fnEnv env2 el <;> cases evalLeanExpr fnEnv env2 er <;>
              simp [evalPureBinOp, evalLeanExpr_LEVar, env_set_self]
            rename_i a b
            cases pyMod a b <;> simp [pure, Except.pure, env_set_self]
    | OpAdd | OpSub | OpMul | OpAnd | OpOr =>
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

end Benchmarks.TranspilerProof
