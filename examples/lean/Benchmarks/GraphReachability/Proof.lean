import Std.WP
import Benchmarks.GraphReachability.Spec
import Benchmarks.GraphReachability.Impl

/-!
# Benchmark 6: Graph Reachability — Verification Proof

Proves `reachImpl g src dst = true ↔ Reachable g src dst` (both soundness and completeness
against the non-executable `inductive` predicate `Reachable`) via `vcgen` + `grind`.
-/

set_option experimental.vcgen true

namespace Benchmarks.GraphReachability

open Std.WP SpecCore

/-! ## `Reachable` and `CountP` helper lemmas -/

private theorem Reachable.trans {g : Graph} {u w v : Nat}
    (h1 : Reachable g u w) (h2 : Reachable g w v) : Reachable g u v := by
  induction h1 with
  | refl => exact h2
  | step hedge _ ih => exact Reachable.step hedge (ih h2)

private theorem Reachable.snoc {g : Graph} {u w v : Nat}
    (h1 : Reachable g u w) (h2 : HasEdge g w v) : Reachable g u v :=
  h1.trans (Reachable.step h2 (Reachable.refl v))

private theorem countP_false_set_true_prefix (a : Array Bool) {idx hi : Nat}
    (hidx : idx < a.size) (hfalse : a[idx] = false) (hhi : hi ≤ a.size) :
    CountP (fun b => b == false) (a.set idx true hidx) 0 hi + (if idx < hi then 1 else 0) =
      CountP (fun b => b == false) a 0 hi := by
  induction hi with
  | zero => simp
  | succ hi ih =>
    have hlt : hi < a.size := by omega
    have hlt_set : hi < (a.set idx true hidx).size := by simp [hlt]
    rw [CountP_succ _ (a.set idx true hidx) (Nat.zero_le _) hlt_set]
    rw [CountP_succ _ a (Nat.zero_le _) hlt]
    have hih := ih (by omega)
    by_cases hEq : idx = hi
    · subst hEq
      have h1 : ¬ (idx < idx) := by omega
      have h2 : idx < idx + 1 := by omega
      simp [Array.getElem_set_self, hfalse, h1, h2] at hih ⊢
      omega
    · have hget : (a.set idx true hidx)[hi] = a[hi] := Array.getElem_set_ne hidx hlt hEq
      rw [hget]
      by_cases hlt' : idx < hi
      · simp only [hlt', show idx < hi + 1 by omega, ↓reduceIte] at hih ⊢
        omega
      · simp only [hlt', show ¬ (idx < hi + 1) by omega, ↓reduceIte] at hih ⊢
        omega

private theorem unvisitedCount_set_true (a : Array Bool) {idx : Nat}
    (hidx : idx < a.size) (hfalse : a[idx] = false) :
    unvisitedCount (a.set idx true hidx) + 1 = unvisitedCount a := by
  unfold unvisitedCount
  have hsz : (a.set idx true hidx).size = a.size := Array.size_set ..
  rw [hsz]
  have h := countP_false_set_true_prefix a hidx hfalse (Nat.le_refl _)
  simpa [hidx] using h

private theorem mem_array_iff_exists_idx {α : Type} {a : Array α} {x : α} :
    x ∈ a ↔ ∃ (i : Nat) (hi : i < a.size), a[i] = x := by
  constructor
  · intro hx
    have hlist : x ∈ a.toList := Array.mem_def.mp hx
    rcases List.getElem_of_mem hlist with ⟨i, hi, heq⟩
    exact ⟨i, by simpa using hi, by simpa using heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact Array.getElem_mem hi

/-! ## `expandNodeM` specification -/

/-- Specification of neighbor expansion: monotonicity, soundness, frontier update, and measure bound. -/
@[spec]
theorem expandNodeM_spec (neighbors : Array Nat) (visited : Array Bool) (worklist : Array Nat) :
    ⦃ True ⦄
      expandNodeM neighbors visited worklist
    ⦃ fun res =>
        res.1.size = visited.size ∧
        (∀ x (hx1 : x < visited.size) (hx2 : x < res.1.size), visited[x] = true → res.1[x] = true) ∧
        (∀ x (hx1 : x < visited.size) (hx2 : x < res.1.size), res.1[x] = true → visited[x] = true ∨ x ∈ neighbors) ∧
        (∀ x (hx1 : x < visited.size) (hx2 : x < res.1.size), res.1[x] = true → visited[x] = false → x ∈ res.2) ∧
        (∀ w ∈ neighbors, ∀ (hw : w < res.1.size), res.1[w] = true) ∧
        (∀ x ∈ worklist, x ∈ res.2) ∧
        (∀ x ∈ res.2, x ∈ worklist ∨ (∃ (hx : x < res.1.size), x ∈ neighbors ∧ res.1[x] = true)) ∧
        2 * unvisitedCount res.1 + res.2.size ≤ 2 * unvisitedCount visited + worklist.size ⦄ := by
  unfold expandNodeM
  vcgen invariants
  · fun exit (vis, wl, j) =>
      j ≤ neighbors.size ∧
      vis.size = visited.size ∧
      (∀ x (hx1 : x < visited.size) (hx2 : x < vis.size), visited[x] = true → vis[x] = true) ∧
      (∀ x (hx1 : x < visited.size) (hx2 : x < vis.size), vis[x] = true → visited[x] = true ∨ x ∈ neighbors) ∧
      (∀ x (hx1 : x < visited.size) (hx2 : x < vis.size), vis[x] = true → visited[x] = false → x ∈ wl) ∧
      (∀ k (hk : k < j) (hkn : k < neighbors.size),
        ∀ (hw : neighbors[k] < vis.size), vis[neighbors[k]] = true) ∧
      (∀ x ∈ worklist, x ∈ wl) ∧
      (∀ x ∈ wl, x ∈ worklist ∨ (∃ (hx : x < vis.size), x ∈ neighbors ∧ vis[x] = true)) ∧
      2 * unvisitedCount vis + wl.size ≤ 2 * unvisitedCount visited + worklist.size ∧
      (exit = true → neighbors.size ≤ j)
  case vc1 => grind
  case vc2 => grind
  case vc3 => grind
  case vc4 => grind
  case vc5 => grind
  case vc6 =>
    rename_i hinv w hw_mem hw_lt
    rcases hinv with ⟨_, _, _, _, _, hdone, _, _, _, hexit⟩
    have hj : neighbors.size ≤ j := hexit rfl
    rcases mem_array_iff_exists_idx.mp hw_mem with ⟨k, hk, rfl⟩
    exact hdone k (by omega) hk hw_lt
  case vc7 => grind
  case vc8 => grind
  case vc9 => grind
  case vc10 =>
    rename_i vis0 wl0 j0 mb hinv hlt _ hw_lt hnotvis
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hjle, hsz, hmono, hsrc, hnew, hdone, hwl_sub, hwl_src, hmeas, _⟩
    have hw_false : vis0[neighbors[j0]] = false := by simpa using hnotvis
    have hmem_w : neighbors[j0] ∈ neighbors := Array.getElem_mem hlt
    have hsz' : vis.size = visited.size := by simp [vis, hsz]
    have hdec : unvisitedCount vis + 1 = unvisitedCount vis0 :=
      unvisitedCount_set_true vis0 hw_lt hw_false
    refine ⟨?_, by omega, hsz', ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
    · grind
    · intro x hx1 hx2 hvx
      have hold := hmono x hx1 (by omega) hvx
      by_cases hEq : neighbors[j0] = x
      · subst hEq; simp [vis, w]
      · simp [vis, w, Array.getElem_set_ne hw_lt (by omega) hEq, hold]
    · intro x hx1 hx2 hvx
      by_cases hEq : neighbors[j0] = x
      · subst hEq; exact Or.inr hmem_w
      · have hold : vis0[x]'(by omega) = true := by
          simpa [vis, w, Array.getElem_set_ne hw_lt (by omega) hEq] using hvx
        exact hsrc x hx1 (by omega) hold
    · intro x hx1 hx2 hvx hvf
      by_cases hEq : neighbors[j0] = x
      · subst hEq; exact Array.mem_push_self
      · have hold : vis0[x]'(by omega) = true := by
          simpa [vis, w, Array.getElem_set_ne hw_lt (by omega) hEq] using hvx
        exact Array.mem_push_of_mem _ (hnew x hx1 (by omega) hold hvf)
    · intro k hk hkn hkw
      by_cases hk_eq : k = j0
      · subst hk_eq; simp [vis, w]
      · have hold := hdone k (by omega) hkn (by omega)
        by_cases hEq : neighbors[j0] = neighbors[k]
        · simp [vis, w, ← hEq]
        · simp [vis, w, Array.getElem_set_ne hw_lt (by omega) hEq, hold]
    · intro x hx
      exact Array.mem_push_of_mem _ (hwl_sub x hx)
    · intro x hx
      rcases Array.mem_push.mp hx with hprev | rfl
      · rcases hwl_src x hprev with h1 | ⟨h1, h2, h3⟩
        · exact Or.inl h1
        · right
          refine ⟨by omega, h2, ?_⟩
          by_cases hEq : neighbors[j0] = x
          · subst hEq; simp [vis, w]
          · simp [vis, w, Array.getElem_set_ne hw_lt (by omega) hEq, h3]
      · right
        exact ⟨by omega, hmem_w, by simp [vis, w]⟩
    · have hwl_sz : wl.size = wl0.size + 1 := by simp [wl]
      omega
  case vc11 =>
    rename_i j0 mb hinv hlt _ hw_lt hvis
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hjle, hsz, hmono, hsrc, hnew, hdone, hwl_sub, hwl_src, hmeas, _⟩
    have hw_true : vis[neighbors[j0]] = true := by simpa using hvis
    refine ⟨?_, by omega, hsz, hmono, hsrc, hnew, ?_, hwl_sub, hwl_src, hmeas, fun h => by cases h⟩
    · grind
    · intro k hk hkn hkw
      by_cases hk_eq : k = j0
      · subst hk_eq; exact hw_true
      · exact hdone k (by omega) hkn hkw
  case vc12 =>
    rename_i j0 mb hinv hlt _ hnotw
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hjle, hsz, hmono, hsrc, hnew, hdone, hwl_sub, hwl_src, hmeas, _⟩
    refine ⟨?_, by omega, hsz, hmono, hsrc, hnew, ?_, hwl_sub, hwl_src, hmeas, fun h => by cases h⟩
    · grind
    · intro k hk hkn hkw
      by_cases hk_eq : k = j0
      · subst hk_eq; exact absurd hkw hnotw
      · exact hdone k (by omega) hkn hkw
  case vc13 => grind
  case vc14 => grind

/-! ## Completeness lemma on closed `visited` tables -/

private theorem visited_closed_reachable {g : Graph} {visited : Array Bool}
    (hsz : visited.size = g.adj.size)
    (hclosed : ∀ u (hu : u < g.adj.size) (hvu_lt : u < visited.size), visited[u] = true →
      ∀ w ∈ g.adj[u], ∀ (_hw : w < g.adj.size) (hvw_lt : w < visited.size), visited[w] = true)
    {u v : Nat} (hreach : Reachable g u v) (hv : v < g.adj.size)
    (hu : u < g.adj.size) (hvis : visited[u]'(by omega) = true) :
    visited[v]'(by omega) = true := by
  induction hreach with
  | refl => exact hvis
  | step hedge hrest ih =>
    rename_i u0 w0 v0
    rcases hedge with ⟨hu0, hw0_mem⟩
    cases hrest with
    | refl => exact hclosed u0 hu0 (by omega) hvis w0 hw0_mem hv (by omega)
    | step hedge2 hrest2 =>
      rcases hedge2 with ⟨hw0_lt, hz_mem⟩
      have hw0_vis : visited[w0]'(by omega) = true :=
        hclosed u0 hu0 (by omega) hvis w0 hw0_mem hw0_lt (by omega)
      exact ih hv hw0_lt hw0_vis

private theorem mem_of_mem_pop {α : Type} {a : Array α} {x : α} (hx : x ∈ a.pop) : x ∈ a := by
  rcases mem_array_iff_exists_idx.mp hx with ⟨i, hi, rfl⟩
  have hi' : i < a.size := by simp at hi; omega
  rw [Array.getElem_pop]
  exact Array.getElem_mem hi'

private theorem mem_of_mem_pop_or_eq_back {α : Type} {a : Array α} (h : 0 < a.size) {x : α}
    (hx : x ∈ a) : x ∈ a.pop ∨ x = a[a.size - 1] := by
  rcases mem_array_iff_exists_idx.mp hx with ⟨i, hi, rfl⟩
  by_cases hlast : i = a.size - 1
  · right; subst hlast; rfl
  · left
    apply mem_array_iff_exists_idx.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [Array.getElem_pop]

/-! ## Main DFS verification proof -/

theorem reachImplM_spec (g : Graph) (src dst : Nat) :
    ⦃ reachPre g src dst ⦄ reachImplM g src dst ⦃ fun r => reachPost g src dst r ⦄ := by
  unfold reachImplM reachPre reachPost
  vcgen invariants
  · fun exit (visited, worklist) =>
      visited.size = g.adj.size ∧
      (∀ (hsrc : src < visited.size), visited[src] = true) ∧
      (∀ u (hu : u < visited.size), visited[u] = true → Reachable g src u) ∧
      (∀ u ∈ worklist, ∃ (hu : u < visited.size), visited[u] = true) ∧
      (∀ u (hu : u < g.adj.size) (huv : u < visited.size), visited[u] = true → u ∉ worklist →
        ∀ w ∈ g.adj[u], ∀ (_hw : w < g.adj.size) (hwv : w < visited.size), visited[w] = true) ∧
      (exit = true → worklist.isEmpty = true)
  case vc1 =>
    rename_i hpre _ vis_init
    have hsz : visited.size = g.adj.size := by simp [visited, vis_init]
    refine ⟨hsz, fun _ => by simp [visited], ?_, ?_, ?_, fun h => by cases h⟩
    · intro u hu hvu
      by_cases hEq : src = u
      · subst hEq; exact Reachable.refl _
      · simp [visited, Array.getElem_set, hEq, vis_init] at hvu
    · intro u hu
      have hEq : u = src := by simpa [worklist] using hu
      subst hEq
      exact ⟨by omega, by simp [visited]⟩
    · intro u hu huv hvu hnotmem
      by_cases hEq : src = u
      · subst hEq
        exact absurd (by simp [worklist]) hnotmem
      · simp [visited, Array.getElem_set, hEq, vis_init] at hvu
  case vc2 =>
    rename_i hpre _ _ _ _ hinv hdst
    rcases hinv with ⟨hsz, hsrc_vis, hsound, _, hclosed, hexit⟩
    have hempty : worklist.isEmpty = true := hexit rfl
    have hwl_sz0 : worklist.size = 0 := by simpa [Array.isEmpty] using hempty
    have hwl_none : ∀ x, x ∉ worklist := by
      intro x hx
      rcases mem_array_iff_exists_idx.mp hx with ⟨i, hi, _⟩
      omega
    constructor
    · intro hvis
      exact hsound dst hdst hvis
    · intro hreach
      exact visited_closed_reachable hsz
        (fun u hu huv hvu w hw hwlt hwv => hclosed u hu huv hvu (hwl_none u) w hw hwlt hwv)
        hreach hpre.2 hpre.1 (hsrc_vis (by omega))
  case vc3 => grind
  case vc4 =>
    rename_i hpre _ _ _ _ wl0 mb hinv hne hwl_pos hu_lt next1 next2 hnext
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    dsimp only at hnext
    rcases hinv with ⟨hmb, hsz, hsrc_vis, hsound, hwl_valid, hclosed, _⟩
    rcases hnext with ⟨hsz', hmono, hsrc_new, hnew_wl, hneighbors_vis, hwl_sub, hwl_src, hmeas⟩
    have hu_mem : wl0[wl0.size - 1] ∈ wl0 := Array.getElem_mem (by omega)
    rcases hwl_valid _ hu_mem with ⟨hu_vis_lt, hu_vis⟩
    have hu_reach : Reachable g src wl0[wl0.size - 1] := hsound _ hu_vis_lt hu_vis
    have hpop_sz : wl0.pop.size = wl0.size - 1 := Array.size_pop ..
    refine ⟨?_, by omega, ?_, ?_, ?_, ?_, fun h => by cases h⟩
    · have hlt_m : 2 * unvisitedCount next1 + next2.size < 2 * unvisitedCount visited + wl0.size := by
        simp only [worklist] at hmeas
        omega
      grind
    · intro hsrc_lt
      exact hmono src (by omega) hsrc_lt (hsrc_vis (by omega))
    · intro x hx hvx
      rcases hsrc_new x (by omega) hx hvx with hold | hmem
      · exact hsound x (by omega) hold
      · exact hu_reach.snoc ⟨hu_lt, hmem⟩
    · intro x hx
      rcases hwl_src x hx with hpop | ⟨hx_lt, _, hx_vis⟩
      · have hx_wl0 : x ∈ wl0 := mem_of_mem_pop hpop
        rcases hwl_valid x hx_wl0 with ⟨hx_v0, hx_vis0⟩
        exact ⟨by omega, hmono x hx_v0 (by omega) hx_vis0⟩
      · exact ⟨hx_lt, hx_vis⟩
    · intro x hx hxv hvx hx_notmem w hw_mem hw_lt hwv
      by_cases hx_eq : x = wl0[wl0.size - 1]
      · simp only [hx_eq] at hw_mem
        exact hneighbors_vis w hw_mem hwv
      · have hx_old_vis : visited[x]'(by omega) = true := by
          cases hvx0 : visited[x]'(by omega)
          · exact absurd (hnew_wl x (by omega) hxv hvx hvx0) hx_notmem
          · rfl
        have hx_not_wl0 : x ∉ wl0 := by
          intro hx_in
          rcases mem_of_mem_pop_or_eq_back hwl_pos hx_in with hpop | heq
          · exact hx_notmem (hwl_sub x hpop)
          · exact hx_eq heq
        have hw_old : visited[w]'(by omega) = true :=
          hclosed x hx (by omega) hx_old_vis hx_not_wl0 w hw_mem hw_lt (by omega)
        exact hmono w (by omega) hwv hw_old
  case vc5 =>
    rename_i hpre _ _ _ _ wl0 mb hinv hne hwl_pos hnotu
    simp only [Lean.Order.meet_prop_eq_and] at hinv
    rcases hinv with ⟨_, hsz, _, _, hwl_valid, _, _⟩
    have hu_mem : wl0[wl0.size - 1] ∈ wl0 := Array.getElem_mem (by omega)
    rcases hwl_valid _ hu_mem with ⟨hu_lt, _⟩
    omega
  case vc6 => grind
  case vc7 => grind
  case vc8 => grind

/-- Main correctness theorem: `reachImpl` decides the non-executable `Reachable` predicate. -/
theorem reach_correct (g : Graph) (src dst : Nat) (h : reachPre g src dst) :
    reachPost g src dst (reachImpl g src dst) :=
  (reachImplM_spec g src dst).le_wp h

end Benchmarks.GraphReachability
