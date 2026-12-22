import GeneratedTypes
import GeneratedSpec
import Impl

/-!
`write_quoted` writes a string that `read_quoted` reads back as the same text.

`reads out` is what the reader knows after reading everything written so far. Each function that appends
to `out` gets one lemma about how `reads out` changes, and the main loop keeps `reads out` equal to the
part of the text already written.
-/

open GeneratedTypes GeneratedSpec

namespace Impl

/-! ## The reader, one character at a time -/

private def reads (out : Array Int) : Reader := out.foldl read_char .BeforeQuote

private theorem reads_push (out : Array Int) (c : Int) : reads (out.push c) = read_char (reads out) c := by
  simp [reads]

private theorem read_quoted_eq {out t : Array Int} (h : reads out = .Finished t) : read_quoted out = some t := by
  have h' : out.toList.foldl read_char Reader.BeforeQuote = .Finished t := by simpa [reads] using h
  simp [read_quoted, Id.run, ← Array.forIn_toList, h']
  rfl

/-- Between two characters, or at the start of a new line. -/
private def Ready (r : Reader) (t : Array Int) : Prop := r = .Inside t ∨ r = .NextLine t true

private theorem ready_backslash {r t} (h : Ready r t) : read_char r 92 = .AfterBackslash t := by
  rcases h with rfl | rfl <;> simp [read_char, read_inside, Id.run, pure]

private theorem ready_quote {r t} (h : Ready r t) : read_char r 34 = .Finished t := by
  rcases h with rfl | rfl <;> simp [read_char, read_inside, Id.run, pure]

private theorem read_plain {r t} {c : Int} (h : r = .Inside t ∨ (r = .NextLine t true ∧ c ≠ 32))
    (hc : is_printable c = true) (h34 : c ≠ 34) (h92 : c ≠ 92) : read_char r c = .Inside (t.push c) := by
  rcases h with rfl | ⟨rfl, h32⟩ <;> simp [read_char, read_inside, Id.run, pure, *]

private theorem read_escaped_space (t : Array Int) : read_char (.AfterBackslash t) 32 = .Inside (t.push 32) := by
  simp [read_char, read_escape, named_escape, Id.run, pure]

/-! ## Escapes -/

private theorem hex_value_digit (d : Nat) (hd : d < 16) :
    hex_value (if d < 10 then 0x30 + (d : Int) else 0x37 + d) = some (d : Int) := by
  have : ∀ d : Fin 16, hex_value (if d.val < 10 then 0x30 + (d.val : Int) else 0x37 + d.val) = some (d.val : Int) := by
    decide
  exact this ⟨d, hd⟩

private theorem pushHex_spec (code : Nat) (hmax : code ≤ 1114111) (t : Array Int) (digits : Nat) (out : Array Int)
    (h0 : 0 < digits) (hr : reads out = .HexCode t ((code / 16 ^ digits : Nat) : Int) digits) :
    reads (pushHex out code digits) = .Inside (t.push code) := by
  induction digits generalizing out with
  | zero => omega
  | succ left ih =>
    have hd : (code >>> (4 * left)) % 16 < 16 := Nat.mod_lt _ (by decide)
    have hval : code / 16 ^ (left + 1) * 16 + (code >>> (4 * left)) % 16 = code / 16 ^ left := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.div_add_mod' (code / 16 ^ left) 16
    have hle : code / 16 ^ left ≤ 1114111 := Nat.le_trans (Nat.div_le_self _ _) hmax
    have hread := hex_value_digit _ hd
    unfold pushHex
    generalize (code >>> (4 * left)) % 16 = d at *
    have hval' : ((code / 16 ^ (left + 1) : Nat) : Int) * 16 + d = ((code / 16 ^ left : Nat) : Int) := by omega
    by_cases hz : left = 0
    · subst hz
      have : ¬ ((code : Int) > 1114111) := by omega
      simp only [pushHex, reads_push, hr]
      simp at hval' 
      simp [read_char, read_hex, Id.run, pure, hread, hval', this]
    · refine ih _ (by omega) ?_
      rw [reads_push, hr]
      generalize code / 16 ^ (left + 1) = q at *
      generalize code / 16 ^ left = q' at *
      have h1 : ¬ ((left : Int) + 1 ≤ 1) := by omega
      simp [read_char, read_hex, Id.run, pure, hread, hval', h1]

private theorem escapeLetter_spec {ch letter : Int} (h : escapeLetter ch = some letter) (t : Array Int) :
    read_char (.AfterBackslash t) letter = .Inside (t.push ch) := by
  unfold escapeLetter at h
  split at h <;> cases h <;> simp [read_char, read_escape, named_escape, Id.run, pure]

private theorem pushEscape_spec (out : Array Int) (ch : Int) (t : Array Int) (hr : Ready (reads out) t)
    (h0 : 0 ≤ ch) (hmax : ch ≤ 1114111) : reads (pushEscape out ch) = .Inside (t.push ch) := by
  have hr1 : reads (out.push 0x5C) = .AfterBackslash t := by rw [reads_push]; exact ready_backslash hr
  have hnat : ((ch.toNat : Nat) : Int) = ch := Int.toNat_of_nonneg h0
  have hex : ∀ (mark : Int) (digits : Nat), 0 < digits → ch.toNat < 16 ^ digits →
      read_char (.AfterBackslash t) mark = .HexCode t 0 digits →
      reads (pushHex ((out.push 0x5C).push mark) ch.toNat digits) = .Inside (t.push ch) := by
    intro mark digits hd hlt hmark
    have := pushHex_spec ch.toNat (by omega) t digits ((out.push 0x5C).push mark) hd
      (by rw [reads_push, hr1, hmark, Nat.div_eq_of_lt hlt]; rfl)
    rwa [hnat] at this
  unfold pushEscape
  dsimp only
  split
  · rename_i letter h
    rw [reads_push, hr1, escapeLetter_spec h]
  · split
    · exact hex 0x78 2 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])
    · split
      · exact hex 0x75 4 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])
      · exact hex 0x55 8 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])

/-! ## Line breaks -/

private theorem pushSpaces_spec (t : Array Int) (count : Nat) (out : Array Int) (b : Bool)
    (hr : reads out = .NextLine t b) (h : 0 < count) : reads (pushSpaces out count) = .NextLine t true := by
  induction count generalizing out b with
  | zero => omega
  | succ n ih =>
    have hr' : reads (out.push 0x20) = .NextLine t true := by
      rw [reads_push, hr]; simp [read_char, Id.run, pure]
    unfold pushSpaces
    by_cases hn : n = 0
    · subst hn; exact hr'
    · exact ih _ true hr' (by omega)

private theorem pushLineBreak_spec (out : Array Int) (indent : Nat) (beforeSpace : Bool) (t : Array Int)
    (hr : Ready (reads out) t) (hi : 1 ≤ indent) :
    reads (pushLineBreak out indent beforeSpace) = if beforeSpace then .AfterBackslash t else .NextLine t true := by
  have h2 : reads ((out.push 0x5C).push 0x0A) = .NextLine t false := by
    rw [reads_push, reads_push, ready_backslash hr]
    simp [read_char, read_escape, Id.run, pure]
  have h3 := pushSpaces_spec t indent _ false h2 hi
  unfold pushLineBreak
  cases beforeSpace
  · simpa using h3
  · simp only [ite_true, reads_push, h3]
    exact ready_backslash (Or.inr rfl)

/-! ## The main loop -/

private theorem isPlain_spec (ch : Int) (allowUnicode : Bool) :
    (isPlain ch allowUnicode = true → is_printable ch = true ∧ ch ≠ 34 ∧ ch ≠ 92) ∧
    (isPlain ch allowUnicode = false → ch ≠ 32) := by
  constructor
  · intro h
    unfold isPlain at h
    unfold is_printable
    split at h
    · simp at h
      have h1 : ch ≠ 8232 := by omega
      have h2 : ch ≠ 8233 := by omega
      have h3 : ch ≠ 65279 := by omega
      have h4 : ch ≤ 126 := by omega
      simp [Id.run, pure, h1, h2, h3, h4, h]
    · simp at h
      rcases h with ⟨_, h | h⟩
      · have h3 : ch ≠ 65279 := by omega
        simp [Id.run, pure, h, h3]
        omega
      · have h1 : ch ≠ 8232 := by omega
        have h2 : ch ≠ 8233 := by omega
        simp [Id.run, pure, h, h1, h2]
        omega
  · rintro h rfl
    simp [isPlain] at h

/-- The first `i` characters of the text. -/
private def upto (text : Array Int) (i : Nat) : Array Int := text.extract 0 i

private theorem upto_succ (text : Array Int) (i : Nat) (h : i < text.size) :
    upto text (i + 1) = (upto text i).push text[i] := by
  simp [upto, Array.push_extract_getElem]

/-- What the reader knows when the writer is about to write `text[i]`. If the backslash that protects a
space has been written, `text[i]` must be a space; at the start of a new line, it must not be one. -/
private def ReadyFor (text : Array Int) (i : Nat) (isProtected : Bool) (r : Reader) : Prop :=
  if isProtected then r = .AfterBackslash (upto text i) ∧ ∃ h : i < text.size, text[i] = 32
  else r = .Inside (upto text i) ∨ (r = .NextLine (upto text i) true ∧ ∀ h : i < text.size, text[i] ≠ 32)

private theorem ready_of_unprotected {text : Array Int} {i : Nat} {r : Reader} (h : ReadyFor text i false r) :
    Ready r (upto text i) := h.imp id And.left

private theorem pushEscape_ready {text : Array Int} {i : Nat} {p allowUnicode : Bool} {out : Array Int}
    (hr : ReadyFor text i p (reads out)) (h : i < text.size) (hplain : isPlain text[i] allowUnicode = false)
    (hchars : ∀ c ∈ text, 0 ≤ c ∧ c ≤ 1114111) :
    reads (pushEscape out text[i]) = .Inside (upto text (i + 1)) := by
  have h32 := (isPlain_spec text[i] allowUnicode).2 hplain
  obtain ⟨h0, hmax⟩ := hchars _ (Array.getElem_mem h)
  cases p
  · rw [upto_succ text i h, pushEscape_spec out _ _ (ready_of_unprotected hr) h0 hmax]
  · exact absurd hr.2.2 h32

private theorem writeFrom_spec (text : Array Int) (indent width : Nat) (allowUnicode : Bool) (hi : 1 ≤ indent)
    (hchars : ∀ c ∈ text, 0 ≤ c ∧ c ≤ 1114111)
    (i : Nat) (out : Array Int) (col : Nat) (afterEscape isProtected : Bool)
    (hle : i ≤ text.size) (hr : ReadyFor text i isProtected (reads out)) :
    Ready (reads (writeFrom text indent width allowUnicode i out col afterEscape isProtected))
      (upto text text.size) := by
  fun_induction writeFrom text indent width allowUnicode i out col afterEscape isProtected
  case case1 i out col _ p hlt ch _ hplain hbreak _ _ ih =>
    obtain ⟨hprint, h34, h92⟩ := (isPlain_spec ch allowUnicode).1 hplain
    have hp : p = false := by cases p <;> simp_all
    subst hp
    refine ih hlt (Or.inl ?_)
    rw [reads_push, pushLineBreak_spec out indent _ _ (ready_of_unprotected hr) hi, upto_succ text i hlt]
    by_cases hsp : ch = 32
    · simp only [hsp, beq_self_eq_true, ite_true]
      rw [read_escaped_space, ← hsp]
    · simp only [beq_eq_false_iff_ne.2 hsp, Bool.false_eq_true, ite_false]
      exact read_plain (Or.inr ⟨rfl, hsp⟩) hprint h34 h92
  case case2 i out _ _ p hlt ch _ hplain _ ih =>
    obtain ⟨hprint, h34, h92⟩ := (isPlain_spec ch allowUnicode).1 hplain
    refine ih hlt (Or.inl ?_)
    rw [reads_push, upto_succ text i hlt]
    cases p
    · exact read_plain (hr.imp id fun h => ⟨h.1, h.2 hlt⟩) hprint h34 h92
    · obtain ⟨hr, _, h32⟩ := hr
      have hsp : ch = 32 := h32
      rw [hr, hsp, read_escaped_space, ← hsp]
  case case3 i out _ _ p hlt ch inner hplain _ out1 _ hbreak beforeSpace _ _ ih =>
    have hr1 := pushEscape_ready hr hlt (by simpa using hplain) hchars
    have hnext : i + 1 < text.size := by
      simp only [inner, Bool.and_eq_true, decide_eq_true_eq] at hbreak
      exact hbreak.1.2
    refine ih hlt ?_
    rw [pushLineBreak_spec out1 indent beforeSpace _ (Or.inl hr1) hi]
    have hget : text.getD (i + 1) 0 = text[i + 1] := by simp [Array.getD, hnext]
    cases hs : beforeSpace
    · exact Or.inr ⟨rfl, fun _ h => by simp [beforeSpace, hget, h] at hs⟩
    · exact ⟨rfl, hnext, by simpa [beforeSpace, hget] using hs⟩
  case case4 i out _ _ p hlt ch _ hplain _ out1 _ _ ih =>
    exact ih hlt (Or.inl (pushEscape_ready hr hlt (by simpa using hplain) hchars))
  case case5 i out _ _ p hge =>
    obtain rfl : i = text.size := by omega
    cases p
    · exact ready_of_unprotected hr
    · obtain ⟨_, h, _⟩ := hr
      omega

end Impl

theorem write_quoted_correct (text : Array (Int)) (column : Int) (indent : Int) (width : Int) (allow_unicode : Bool) (h_pre : GeneratedSpec.write_quoted_pre text column indent width allow_unicode) :
    GeneratedSpec.write_quoted_post text column indent width allow_unicode (Impl.write_quoted text column indent width allow_unicode) := by
  obtain ⟨hchars, ⟨_, hi⟩, _, _⟩ := h_pre
  have h := Impl.writeFrom_spec text indent.toNat width.toNat allow_unicode (by omega) hchars 0
    ((Array.mkEmpty (text.size + 2)).push 0x22) (column.toNat + 1) false false (Nat.zero_le _)
    (Or.inl (by simp [Impl.reads, Impl.upto, read_char, Id.run, pure]))
  have hfinal : Impl.upto text text.size = text := by simp [Impl.upto]
  exact Impl.read_quoted_eq (by
    unfold Impl.write_quoted
    rw [Impl.reads_push, Impl.ready_quote h, hfinal])

