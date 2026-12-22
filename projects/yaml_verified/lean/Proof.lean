import Aeneas
import YamlVerified.Types
import YamlVerified.Funs
import GeneratedTypes
import GeneratedSpec
import RustBridge

/-!
`write_quoted` writes a string that `read_quoted` reads back as the same text.

`reads out` is what the reader knows after reading everything written so far. Each function that appends
to `out` gets one lemma about how `reads out` changes, and the main loop keeps `reads out` equal to the
part of the text already written.
-/

open Aeneas Aeneas.Std Result
open GeneratedTypes GeneratedSpec

/-! ## The reader, one character at a time -/

private def reads (out : alloc.vec.Vec U32) : Reader :=
  out.val.foldl (fun r c => read_char r (c.val : Int)) Reader.BeforeQuote

private theorem reads_append {out out' : alloc.vec.Vec U32} {s : List U32} (h : out'.val = out.val ++ s) :
    reads out' = s.foldl (fun r c => read_char r (c.val : Int)) (reads out) := by
  simp [reads, h]

private theorem reads_push {out out' : alloc.vec.Vec U32} {c : U32} (h : out'.val = out.val ++ [c]) :
    reads out' = read_char (reads out) (c.val : Int) := by
  simp [reads, h]

private theorem length_push {out out' : alloc.vec.Vec U32} {c : U32} (h : out'.val = out.val ++ [c]) :
    out'.length = out.length + 1 := by
  simp [alloc.vec.Vec.length, h]

private theorem read_quoted_eq (out : alloc.vec.Vec U32) (t : Array Int) (h : reads out = .Finished t) :
    read_quoted (RustBridge.toSpecVec RustBridge.toSpecInt_U32 out) = some t := by
  have hfold : (out.val.map RustBridge.toSpecInt_U32).foldl read_char Reader.BeforeQuote = .Finished t := by
    rw [List.foldl_map]; exact h
  simp [read_quoted, Id.run, hfold]
  rfl

/-- Between two characters, or at the start of a new line. -/
private def Ready (r : Reader) (t : Array Int) : Prop := r = .Inside t ∨ r = .NextLine t true

private theorem ready_backslash {r t} (h : Ready r t) : read_char r 92 = .AfterBackslash t := by
  rcases h with rfl | rfl <;> simp [read_char, read_inside, Id.run, pure]

private theorem ready_quote {r t} (h : Ready r t) : read_char r 34 = .Finished t := by
  rcases h with rfl | rfl <;> simp [read_char, read_inside, Id.run, pure]

private theorem read_plain {r t} {c : Int} (h : r = .Inside t ∨ (r = .NextLine t true ∧ c ≠ 32))
    (hc : is_printable c = true) (h34 : c ≠ 34) (h92 : c ≠ 92) : read_char r c = .Inside (t ++ #[c]) := by
  rcases h with rfl | ⟨rfl, h32⟩ <;> simp [read_char, read_inside, Id.run, pure, *]

private theorem read_escaped_space (t : Array Int) : read_char (.AfterBackslash t) 32 = .Inside (t ++ #[32]) := by
  simp [read_char, read_escape, named_escape, Id.run, pure]

/-! ## Escapes -/

private theorem hex_step (t : Array Int) (a d m : Nat) (c : Int) (hd : d < 16)
    (hc : c = if d < 10 then (48 + d : Int) else 55 + d) (hm : 0 < m) (hv : a * 16 + d ≤ 1114111) :
    read_char (.HexCode t (a : Int) (m : Int)) c =
      if 1 < m then .HexCode t ((a * 16 + d : Nat) : Int) ((m - 1 : Nat) : Int)
      else .Inside (t ++ #[((a * 16 + d : Nat) : Int)]) := by
  have hval : hex_value c = some (d : Int) := by
    subst hc
    by_cases h10 : d < 10
    · have h1 : (48 : Int) ≤ 48 + d := by omega
      have h2 : (48 : Int) + d ≤ 57 := by omega
      simp [hex_value, Id.run, pure, h10, h2]
    · have h1 : ¬ ((55 : Int) + d ≤ 57) := by omega
      have h2 : (65 : Int) ≤ 55 + d := by omega
      have h3 : (55 : Int) + d ≤ 70 := by omega
      simp [hex_value, Id.run, pure, h10, h1, h2, h3]
      omega
  have hle : ¬ ((a : Int) * 16 + d > 1114111) := by omega
  by_cases h1 : 1 < m
  · have h1' : (m : Int) > 1 := by omega
    have h2 : (m : Int) - 1 = ((m - 1 : Nat) : Int) := by omega
    simp [read_char, read_hex, Id.run, pure, hval, h1, h1', h2]
  · have h1' : ¬ ((m : Int) > 1) := by omega
    simp [read_char, read_hex, Id.run, pure, hval, h1, h1', hle]

private theorem u32_lt_ten_iff {d : U32} : d < 10#u32 ↔ d.val < 10 := by
  constructor <;> intro h <;> scalar_tac

private theorem push_hex_spec (out : alloc.vec.Vec U32) (code digits : U32) (t : Array Int)
    (hr : reads out = .HexCode t 0 (digits.val : Int)) (h0 : 0 < digits.val) (h8 : digits.val ≤ 8)
    (hcode : code.val < 16 ^ digits.val) (hmax : code.val ≤ 1114111)
    (hlen : out.length + digits.val ≤ Usize.max) :
    YamlVerified.push_hex out code digits ⦃ out' =>
      reads out' = .Inside (t ++ #[(code.val : Int)]) ∧ out'.length = out.length + digits.val ⦄ := by
  unfold YamlVerified.push_hex YamlVerified.push_hex_loop
  apply loop.spec_decr_nat
    (fun (s : alloc.vec.Vec U32 × U32) => s.2.val)
    (fun s => s.2.val ≤ digits.val ∧ s.1.length + s.2.val = out.length + digits.val ∧
      reads s.1 = if 0 < s.2.val then .HexCode t ((code.val / 16 ^ s.2.val : Nat) : Int) (s.2.val : Int)
        else .Inside (t ++ #[(code.val : Int)]))
  · rintro ⟨o, left⟩ ⟨hle, hl, ho⟩
    simp only [YamlVerified.push_hex_loop.body] at *
    split
    · rename_i hpos
      have hpos' : 0 < left.val := by scalar_tac
      simp only [hpos', ite_true] at ho
      step as ⟨left1, hleft1⟩
      have hl1 : left.val = left1.val + 1 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨digit, hdigit⟩
      have hi1' : i1.val = code.val / 16 ^ left1.val := by
        rw [hi1, hi, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
      have hd : digit.val < 16 := by rw [hdigit]; exact Nat.mod_lt _ (by norm_num)
      have hval : code.val / 16 ^ left.val * 16 + digit.val = code.val / 16 ^ left1.val := by
        rw [hdigit, hi1', hl1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        simpa using Nat.div_add_mod' (code.val / 16 ^ left1.val) 16
      have hbound : code.val / 16 ^ left1.val ≤ 1114111 := le_trans (Nat.div_le_self _ _) hmax
      have key : ∀ (o' : alloc.vec.Vec U32) (c : U32), o'.val = o.val ++ [c] →
          (c.val : Int) = (if digit.val < 10 then (48 + digit.val : Int) else 55 + digit.val) →
          reads o' = if 0 < left1.val then .HexCode t ((code.val / 16 ^ left1.val : Nat) : Int) (left1.val : Int)
            else .Inside (t ++ #[(code.val : Int)]) := by
        intro o' c ho' hc
        rw [reads_push ho', ho, hex_step t _ digit.val left.val c.val hd hc hpos' (by omega), hval]
        by_cases hz : left1.val = 0
        · simp [hl1, hz]
        · simp [hl1, Nat.pos_of_ne_zero hz]
      split
      · rename_i hlt
        step as ⟨c, hc⟩
        step as ⟨o', ho'⟩
        have hl' := length_push ho'
        refine ⟨by omega, by omega, key o' c ho' ?_, by omega⟩
        have : digit.val < 10 := u32_lt_ten_iff.1 hlt
        have hc' : c.val = 48 + digit.val := by simpa using hc
        rw [ite_eq_left this]; omega
      · rename_i hge
        step as ⟨c, hc⟩
        step as ⟨o', ho'⟩
        have hl' := length_push ho'
        refine ⟨by omega, by omega, key o' c ho' ?_, by omega⟩
        have : ¬ digit.val < 10 := fun h => hge (u32_lt_ten_iff.2 h)
        have hc' : c.val = 55 + digit.val := by simpa using hc
        rw [ite_eq_right this]; omega
    · rename_i hpos
      have hz : left.val = 0 := by scalar_tac
      simp [hz] at ho hl ⊢
      exact ⟨ho, hl⟩
  · refine ⟨le_refl _, rfl, ?_⟩
    simp [h0, hr, Nat.div_eq_of_lt hcode]

/-- `read_char` after a backslash, for the letters that `escape_letter` returns. -/
private theorem escape_letter_spec (ch : U32) (t : Array Int) :
    YamlVerified.escape_letter ch ⦃ letter =>
      letter.val ≠ 0 → read_char (.AfterBackslash t) (letter.val : Int) = .Inside (t ++ #[(ch.val : Int)]) ⦄ := by
  unfold YamlVerified.escape_letter
  split <;> simp [read_char, read_escape, named_escape, Id.run, pure, YamlVerified.QUOTE, YamlVerified.BACKSLASH] <;> rfl

private theorem push_escape_spec (out : alloc.vec.Vec U32) (ch : U32) (t : Array Int)
    (hr : Ready (reads out) t) (hmax : ch.val ≤ 1114111) (hlen : out.length + 10 ≤ Usize.max) :
    YamlVerified.push_escape out ch ⦃ out' =>
      reads out' = .Inside (t ++ #[(ch.val : Int)]) ∧
      out.length + 2 ≤ out'.length ∧ out'.length ≤ out.length + 10 ⦄ := by
  unfold YamlVerified.push_escape
  step as ⟨out1, h1⟩
  have hl1 := length_push h1
  have hr1 : reads out1 = .AfterBackslash t := by
    rw [reads_push h1]; simpa [YamlVerified.BACKSLASH] using ready_backslash hr
  step with escape_letter_spec ch t as ⟨letter, hletter⟩
  have hex : ∀ (o : alloc.vec.Vec U32) (mark digits : U32), o.val = out1.val ++ [mark] →
      read_char (.AfterBackslash t) (mark.val : Int) = .HexCode t 0 (digits.val : Int) →
      2 ≤ digits.val → digits.val ≤ 8 → ch.val < 16 ^ digits.val →
      YamlVerified.push_hex o ch digits ⦃ out' =>
        reads out' = .Inside (t ++ #[(ch.val : Int)]) ∧
        out.length + 2 ≤ out'.length ∧ out'.length ≤ out.length + 10 ⦄ := by
    intro o mark digits ho hmark h2 h8 hch
    have hl := length_push ho
    step with push_hex_spec o ch digits t (by rw [reads_push ho, hr1, hmark]) (by omega) h8 hch hmax
      (by omega) as ⟨out', hr', hl'⟩
    exact ⟨hr', by omega, by omega⟩
  split
  · rename_i hne
    have hne' : letter.val ≠ 0 := by
      intro h; simp at hne; exact hne h
    step as ⟨out', h'⟩
    have hl' := length_push h'
    exact ⟨by rw [reads_push h', hr1, hletter hne'], by omega, by omega⟩
  · split
    · step as ⟨o, ho⟩
      exact hex o _ 2#u32 ho (by simp [read_char, read_escape, Id.run, pure]) (by simp) (by simp)
        (by simp; scalar_tac)
    · split
      · step as ⟨o, ho⟩
        exact hex o _ 4#u32 ho (by simp [read_char, read_escape, Id.run, pure]) (by simp) (by simp)
          (by simp; scalar_tac)
      · step as ⟨o, ho⟩
        exact hex o _ 8#u32 ho (by simp [read_char, read_escape, Id.run, pure]) (by simp) (by simp)
          (by simp; scalar_tac)

/-! ## Line breaks -/

private theorem read_spaces (t : Array Int) (b : Bool) (n : Nat) (h : 0 < n) :
    (List.replicate n YamlVerified.SPACE).foldl (fun r c => read_char r (c.val : Int)) (.NextLine t b) =
      .NextLine t true := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    have hs : read_char (.NextLine t b) (YamlVerified.SPACE.val : Int) = .NextLine t true := by
      simp [YamlVerified.SPACE, read_char, Id.run, pure]
    rw [List.replicate_succ, List.foldl_cons, hs]
    cases n with
    | zero => rfl
    | succ n => exact ih true (by omega)

private theorem push_line_break_spec (out : alloc.vec.Vec U32) (indent : Usize) (before_space : Bool)
    (t : Array Int) (hr : Ready (reads out) t) (hi : 1 ≤ indent.val)
    (hlen : out.length + indent.val + 3 ≤ Usize.max) :
    YamlVerified.push_line_break out indent before_space ⦃ out' =>
      reads out' = (if before_space then .AfterBackslash t else .NextLine t true) ∧
      out'.length = out.length + indent.val + (if before_space then 3 else 2) ⦄ := by
  unfold YamlVerified.push_line_break
  step as ⟨out1, h1⟩
  have hl1 := length_push h1
  have hr1 : reads out1 = .AfterBackslash t := by
    rw [reads_push h1]; simpa [YamlVerified.BACKSLASH] using ready_backslash hr
  step as ⟨out2, h2⟩
  have hl2 := length_push h2
  have hr2 : reads out2 = .NextLine t false := by
    rw [reads_push h2, hr1]
    simp [YamlVerified.NEWLINE, read_char, read_escape, Id.run, pure]
  step as ⟨i, hi'⟩
  step as ⟨out3, h3⟩
  have h3' : out3.val = out2.val ++ List.replicate indent.val YamlVerified.SPACE := by
    have hlen2 : out2.val.length = out2.length := rfl
    have hi2 : i.val = out2.val.length + indent.val := by simpa using hi'
    simp [h3, List.resize, hi2, List.take_of_length_le]
  have hl3 : out3.length = out2.length + indent.val := by simp [alloc.vec.Vec.length, h3']
  have hr3 : reads out3 = .NextLine t true := by
    rw [reads_append h3', hr2]; exact read_spaces t false _ hi
  cases before_space
  · simp only [WP.spec_ok, Bool.false_eq_true, ite_false]
    exact ⟨hr3, by omega⟩
  · simp only [ite_true]
    step as ⟨out', h'⟩
    have hl' := length_push h'
    refine ⟨?_, by omega⟩
    rw [reads_push h', hr3]
    simpa [YamlVerified.BACKSLASH] using ready_backslash (Or.inr rfl)

/-! ## The main loop -/

private theorem is_printable_iff (c : Int) : is_printable c = true ↔
    c ≠ 8232 ∧ c ≠ 8233 ∧ c ≠ 65279 ∧ (32 ≤ c ∧ c ≤ 126 ∨ 160 ≤ c ∧ c ≤ 55295 ∨ 57344 ≤ c ∧ c ≤ 65533) := by
  unfold is_printable
  by_cases h1 : c = 8232 <;> by_cases h2 : c = 8233 <;> by_cases h3 : c = 65279 <;>
    simp [Id.run, pure, h1, h2, h3, or_assoc]

set_option maxRecDepth 4096 in
private theorem is_plain_spec (ch : U32) (allow_unicode : Bool) :
    YamlVerified.is_plain ch allow_unicode ⦃ b =>
      (b = true → is_printable (ch.val : Int) = true ∧ ch.val ≠ 34 ∧ ch.val ≠ 92) ∧
      (b = false → ch.val ≠ 32) ⦄ := by
  simp only [is_printable_iff]
  unfold YamlVerified.is_plain YamlVerified.SPACE YamlVerified.QUOTE YamlVerified.BACKSLASH
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals simp only [bne_iff_ne, ne_eq, Bool.not_eq_true] at *
  all_goals constructor <;> intro h
  all_goals first | (simp at h; done) | scalar_tac | (simp at h; scalar_tac)

private theorem space_iff {c : U32} : c = YamlVerified.SPACE ↔ c.val = 32 := by
  unfold YamlVerified.SPACE
  constructor <;> intro h <;> scalar_tac

/-- The first `i` characters of the text, as the specification sees them. -/
private def upto (text : Slice U32) (i : Nat) : Array Int :=
  ((text.val.take i).map (fun c => (c.val : Int))).toArray

private theorem upto_succ (text : Slice U32) (i : Nat) (h : i < text.val.length) :
    upto text (i + 1) = upto text i ++ #[(text.val[i].val : Int)] := by
  unfold upto
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_toArray]

/-- What the reader knows when the writer is about to write `text[i]`. If the backslash that protects a
space has been written, `text[i]` must be a space; at the start of a new line, it must not be one. -/
private def ReadyFor (text : Slice U32) (i : Nat) (isProtected : Bool) (r : Reader) : Prop :=
  if isProtected then r = .AfterBackslash (upto text i) ∧ ∃ h : i < text.val.length, text.val[i].val = 32
  else r = .Inside (upto text i) ∨
    (r = .NextLine (upto text i) true ∧ ∀ h : i < text.val.length, text.val[i].val ≠ 32)

private structure LoopInv (text : Slice U32) (column indent : Usize)
    (out : alloc.vec.Vec U32) (col : Usize) (isProtected : Bool) (i : Nat) : Prop where
  le : i ≤ text.val.length
  ready : ReadyFor text i isProtected (reads out)
  length : out.length ≤ 1 + i * (indent.val + 13)
  col : col.val ≤ column.val + out.length

private theorem write_quoted_loop_spec (text : Slice U32) (column indent width n : Usize) (allow_unicode : Bool)
    (out : alloc.vec.Vec U32) (col : Usize)
    (hn : n.val = text.val.length) (hi : 1 ≤ indent.val)
    (hchars : ∀ c ∈ text.val, c.val ≤ 1114111)
    (hfits : column.val + 2 + text.val.length * (indent.val + 13) ≤ U32.max)
    (h : LoopInv text column indent out col false 0) :
    YamlVerified.write_quoted_loop text indent width allow_unicode n out col false false 0#usize ⦃ out' =>
      Ready (reads out') (upto text text.val.length) ∧
      out'.length ≤ 1 + text.val.length * (indent.val + 13) ⦄ := by
  have hmax : U32.max ≤ Usize.max := by scalar_tac
  unfold YamlVerified.write_quoted_loop
  apply loop.spec_decr_nat
    (fun (s : alloc.vec.Vec U32 × Usize × Bool × Bool × Usize) => n.val - s.2.2.2.2.val)
    (fun s => LoopInv text column indent s.1 s.2.1 s.2.2.2.1 s.2.2.2.2.val)
  · rintro ⟨o, c, ae, p, i⟩ ⟨hle, hready, hlen, hcol⟩
    simp only [YamlVerified.write_quoted_loop.body] at *
    split
    · rename_i hlt
      have hlt' : i.val < text.val.length := by scalar_tac
      have hK : (i.val + 1) * (indent.val + 13) ≤ text.val.length * (indent.val + 13) :=
        Nat.mul_le_mul_right _ hlt'
      rw [Nat.add_mul, Nat.one_mul] at hK
      step as ⟨ch, hch⟩
      have hch' : ch = text.val[i.val] := by simpa using hch
      have hchmax : ch.val ≤ 1114111 := by rw [hch']; exact hchars _ (List.getElem_mem _)
      have hnext := upto_succ text i.val hlt'
      rw [← hch'] at hnext
      refine WP.spec_bind (Pₘ := fun inner => inner = true → i.val + 1 < text.val.length) ?_ ?_
      · split
        · step as ⟨i1, hi1⟩
          intro h
          scalar_tac
        · simp
      intro inner hinner
      step with is_plain_spec ch allow_unicode as ⟨b, hb1, hb2⟩
      refine WP.spec_bind (Pₘ := fun (r : alloc.vec.Vec U32 × Usize × Bool × Bool) =>
        ReadyFor text (i.val + 1) r.2.2.2 (reads r.1) ∧
        r.1.length ≤ o.length + (indent.val + 13) ∧ r.2.1.val ≤ column.val + r.1.length) ?_ ?_
      · cases b
        · -- `ch` is written as an escape
          have h32 := hb2 rfl
          have hp : p = false := by
            cases p
            · rfl
            · obtain ⟨_, h', h⟩ := by simpa [ReadyFor] using hready
              rw [← hch'] at h; exact absurd h h32
          subst hp
          have hr : Ready (reads o) (upto text i.val) := by
            simp only [ReadyFor, Bool.false_eq_true, ite_false] at hready
            exact hready.imp id And.left
          simp only [Bool.false_eq_true, ite_false]
          step with push_escape_spec o ch _ hr hchmax (by omega) as ⟨o2, hr2, hl2, hu2⟩
          rw [← hnext] at hr2
          step as ⟨i2, hi2⟩
          step as ⟨c2, hc2⟩
          have hi2' : i2.val = o2.length - o.length := by simpa using hi2
          have hdone : ReadyFor text (i.val + 1) false (reads o2) := by simp [ReadyFor, hr2]
          split
          · rename_i hin
            have hin' := hinner hin
            step as ⟨i4, hi4⟩
            split
            · step as ⟨i5, hi5⟩
              step as ⟨ch', hch2⟩
              have hch2' : ch'.val = (text.val[i.val + 1]).val := by simp [hch2, hi5]
              step with push_line_break_spec o2 indent (ch' = YamlVerified.SPACE) _ (Or.inl hr2) hi (by omega) as ⟨o3, hr3, hl3⟩
              by_cases hsp : ch' = YamlVerified.SPACE
              · simp only [hsp, decide_true, ite_true] at hr3 hl3 ⊢
                step as ⟨c3, hc3⟩
                refine ⟨?_, by omega, by omega⟩
                simp only [ReadyFor, ite_true]
                exact ⟨hr3, hin', by rw [← hch2']; exact space_iff.1 hsp⟩
              · simp only [hsp, decide_false, Bool.false_eq_true, ite_false] at hr3 hl3 ⊢
                simp only [Std.bind_ok, WP.spec_ok]
                refine ⟨?_, by omega, by omega⟩
                simp only [ReadyFor, Bool.false_eq_true, ite_false]
                exact Or.inr ⟨hr3, fun _ h => hsp (space_iff.2 (by rw [hch2']; exact h))⟩
            · simp only [Std.bind_ok]
              exact (WP.spec_ok _).2 ⟨hdone, by dsimp only; omega, by dsimp only; omega⟩
          · simp only [Std.bind_ok]
            exact (WP.spec_ok _).2 ⟨hdone, by dsimp only; omega, by dsimp only; omega⟩
        · -- `ch` is written as it is
          obtain ⟨hprint, h34, h92⟩ := hb1 rfl
          simp only [ite_true]
          refine WP.spec_bind (Pₘ := fun (r : alloc.vec.Vec U32 × Usize) =>
            read_char (reads r.1) (ch.val : Int) = .Inside (upto text (i.val + 1)) ∧
            r.1.length ≤ o.length + (indent.val + 3) ∧ r.2.val ≤ column.val + r.1.length) ?_ ?_
          · have hsame : read_char (reads o) (ch.val : Int) = .Inside (upto text (i.val + 1)) := by
              rw [hnext]
              cases p
              · simp only [ReadyFor, Bool.false_eq_true, ite_false] at hready
                refine read_plain (hready.imp id fun h => ⟨h.1, ?_⟩) hprint (by omega) (by omega)
                have := h.2 hlt'
                rw [← hch'] at this
                omega
              · obtain ⟨hr, _, h⟩ : reads o = .AfterBackslash (upto text i.val) ∧
                    ∃ h : i.val < text.val.length, text.val[i.val].val = 32 := by
                  simpa only [ReadyFor, ite_true] using hready
                rw [← hch'] at h
                rw [hr, h]
                exact read_escaped_space _
            have hbreak : p = false →
                (do
                  let out3 ← YamlVerified.push_line_break o indent (decide (ch = YamlVerified.SPACE))
                  let i1 ← if ch = YamlVerified.SPACE then indent + 1#usize else ok indent
                  ok (out3, i1)) ⦃ r =>
                read_char (reads r.1) (ch.val : Int) = .Inside (upto text (i.val + 1)) ∧
                r.1.length ≤ o.length + (indent.val + 3) ∧ r.2.val ≤ column.val + r.1.length ⦄ := by
              intro hp
              subst hp
              have hr : Ready (reads o) (upto text i.val) := by
                simp only [ReadyFor, Bool.false_eq_true, ite_false] at hready
                exact hready.imp id And.left
              step with push_line_break_spec o indent (ch = YamlVerified.SPACE) _ hr hi (by omega) as ⟨o3, hr3, hl3⟩
              rw [hnext]
              by_cases hsp : ch = YamlVerified.SPACE
              · have h32 : ch.val = 32 := space_iff.1 hsp
                simp only [hsp, decide_true, ite_true] at hr3 hl3 ⊢
                step as ⟨c3, hc3⟩
                refine ⟨?_, by omega, by omega⟩
                rw [hr3, ← hsp, h32]
                exact read_escaped_space _
              · simp only [hsp, decide_false, Bool.false_eq_true, ite_false] at hr3 hl3 ⊢
                simp only [Std.bind_ok, WP.spec_ok]
                refine ⟨?_, by omega, by omega⟩
                refine read_plain (Or.inr ⟨hr3, ?_⟩) hprint (by omega) (by omega)
                intro h
                exact hsp (space_iff.2 (by omega))
            have hkeep : (ok (o, c) : Result (alloc.vec.Vec U32 × Usize)) ⦃ r =>
                read_char (reads r.1) (ch.val : Int) = .Inside (upto text (i.val + 1)) ∧
                r.1.length ≤ o.length + (indent.val + 3) ∧ r.2.val ≤ column.val + r.1.length ⦄ := by
              simp only [WP.spec_ok]
              exact ⟨hsame, by omega, hcol⟩
            by_cases hsp : ch = YamlVerified.SPACE <;>
              simp only [hsp, decide_true, decide_false, ite_true, ite_false] at hbreak hkeep ⊢ <;>
              repeat' first | exact hkeep | exact hbreak (by simpa using ‹¬p = true›) | split
          · rintro ⟨o2, c2⟩ ⟨hr2, hl2, hc2⟩
            simp only at hr2 hl2 hc2 ⊢
            step as ⟨o3, ho3⟩
            have hl3 := length_push ho3
            step as ⟨c3, hc3⟩
            refine ⟨?_, by omega, by omega⟩
            simp [ReadyFor, reads_push ho3, hr2]
      · rintro ⟨o', c', ae', p'⟩ ⟨hr', hl', hc'⟩
        simp only at hr' hl' hc' ⊢
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, by rw [hi1]; exact hr', ?_, hc'⟩, by scalar_tac⟩
        rw [hi1, Nat.add_mul, Nat.one_mul]; omega
    · rename_i hge
      have hi' : i.val = text.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi'] at hready hlen
      refine ⟨?_, hlen⟩
      cases p
      · simp only [ReadyFor, Bool.false_eq_true, ite_false] at hready
        exact hready.imp id And.left
      · simp [ReadyFor] at hready
  · exact h

private theorem fits_int {t : Array Int} {c i : Int} (h : fits t c i = true) :
    c + 2 + (t.size : Int) * (i + 13) < 4294967296 := of_decide_eq_true h

private theorem fits_nat {text : Slice U32} {column indent : Usize}
    (h : fits (RustBridge.toSpecSlice RustBridge.toSpecInt_U32 text) (RustBridge.toSpecInt_Usize column)
      (RustBridge.toSpecInt_Usize indent) = true) :
    column.val + 2 + text.val.length * (indent.val + 13) ≤ U32.max := by
  have h' := fits_int h
  rw [RustBridge.toSpecSlice_size] at h'
  have hK : (text.val.length : Int) * ((indent.val : Int) + 13) =
      ((text.val.length * (indent.val + 13) : Nat) : Int) := by push_cast; rfl
  simp only [RustBridge.toSpecInt_Usize, hK] at h'
  have := U32.max_eq
  omega

private theorem chars_nat {text : Slice U32}
    (h : ∀ c ∈ RustBridge.toSpecSlice RustBridge.toSpecInt_U32 text, 0 ≤ c ∧ c ≤ 1114111) :
    ∀ c ∈ text.val, c.val ≤ 1114111 := by
  intro c hc
  have := (h (c.val : Int) (by simp only [RustBridge.toSpecSlice, List.mem_toArray]; exact List.mem_map.2 ⟨c, hc, rfl⟩)).2
  omega

theorem write_quoted_correct (text : Slice U32) (column : Usize) (indent : Usize) (width : Usize) (allow_unicode : Bool) (h_pre : GeneratedSpec.write_quoted_pre ((RustBridge.toSpecSlice RustBridge.toSpecInt_U32) text) (RustBridge.toSpecInt_Usize column) (RustBridge.toSpecInt_Usize indent) (RustBridge.toSpecInt_Usize width) allow_unicode) :
    YamlVerified.write_quoted text column indent width allow_unicode ⦃ res => GeneratedSpec.write_quoted_post ((RustBridge.toSpecSlice RustBridge.toSpecInt_U32) text) (RustBridge.toSpecInt_Usize column) (RustBridge.toSpecInt_Usize indent) (RustBridge.toSpecInt_Usize width) allow_unicode ((RustBridge.toSpecVec RustBridge.toSpecInt_U32) res) ⦄ := by
  obtain ⟨hchars, ⟨_, hi⟩, _, hfits⟩ := h_pre
  have hi' : 1 ≤ indent.val := by simpa using hi
  have hchars' := chars_nat hchars
  have hfits' := fits_nat hfits
  have hmax : U32.max ≤ Usize.max := by scalar_tac
  have hK : text.val.length ≤ text.val.length * (indent.val + 13) := Nat.le_mul_of_pos_right _ (by omega)
  have hn : (Slice.len text).val = text.val.length := by simp
  unfold YamlVerified.write_quoted GeneratedSpec.write_quoted_post
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨i, hi2⟩
  step as ⟨out1, h1⟩
  have hl1 := length_push h1
  step as ⟨col, hcol⟩
  have hr1 : reads out1 = .Inside #[] := by
    rw [reads_push h1]
    simp [reads, YamlVerified.QUOTE, read_char, Id.run, pure]
  have hl0 : out1.length = 1 := by simp [alloc.vec.Vec.length, h1]
  step with write_quoted_loop_spec text column indent width _ allow_unicode out1 col hn hi' hchars' hfits'
    ⟨by omega, by simp [ReadyFor, hr1, upto], by omega, by omega⟩ as ⟨out2, hr2, hl2⟩
  step as ⟨res, hres⟩
  have hdone : reads res = .Finished (upto text text.val.length) := by
    rw [reads_push hres]; simpa [YamlVerified.QUOTE] using ready_quote hr2
  rw [read_quoted_eq res _ hdone]
  simp [upto]
