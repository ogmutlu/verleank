import GeneratedTypes
import GeneratedSpec
import Impl

/-!
`dump` writes YAML that `read_document` reads back as the same data.

`read_document` works in two steps, and so does the proof:

1. `lex out` is the list of pieces in everything written so far. Appending a character changes only the last
   piece, so each function that appends to `out` gets one lemma about the pieces it adds.
2. Adding those pieces one by one builds the parts. `Writes out out' parts` says that going from `out` to
   `out'` adds exactly `parts`, whatever came before. For a whole value, that is one part: the value itself.
-/

open GeneratedTypes GeneratedSpec

namespace Impl

/-! ## Step 1: how the pieces change with each character -/

private def lex (out : Array Int) : Array Piece := out.foldl add_char #[]

private theorem lex_push (out : Array Int) (c : Int) : lex (out.push c) = add_char (lex out) c := by
  simp [lex]

private theorem split_eq (yaml : Array Int) : split yaml = lex yaml := by
  simp [split, lex, Id.run]
  rfl

/-- The next character starts a new piece, unless it is a skipped space. -/
private def Fresh (pieces : Array Piece) : Prop :=
  pieces = #[] ∨ ∃ (before : Array Piece) (m : Int), pieces = before.push (.Mark m)

/-- The last piece is not a string that is still open. -/
private def Closed (pieces : Array Piece) : Prop :=
  Fresh pieces ∨ (∃ (before : Array Piece) (w : Array Int), pieces = before.push (.Word w)) ∨
    ∃ (before : Array Piece) (t : Array Int), pieces = before.push (.Quoted (.Finished t))

private theorem fresh_push (pieces : Array Piece) (m : Int) : Fresh (pieces.push (.Mark m)) := Or.inr ⟨_, _, rfl⟩

private theorem add_char_push (before : Array Piece) (p : Piece) (c : Int) :
    add_char (before.push p) c =
      match p with
      | .Quoted r => if is_finished r then (before.push p).push (new_piece c) else before.push (.Quoted (read_char r c))
      | .Word w => if is_word_char c then before.push (.Word (w.push c)) else (before.push p).push (new_piece c)
      | .Mark m => if c = 32 ∧ (m = 44 ∨ m = 58) then before.push p else (before.push p).push (new_piece c) := by
  have h1 : ((before.push p).size : Int) - 1 = before.size := by simp
  have h2 : ¬ ((before.size : Int) < 0) := by omega
  simp only [add_char, Id.run, h1, h2, ite_false, Int.toNat_natCast, Array.getElem?_push_size, Option.getD_some]
  cases p <;> simp [pure] <;> grind

private theorem add_char_fresh {pieces : Array Piece} (h : Fresh pieces) {c : Int} (hc : c ≠ 32) :
    add_char pieces c = pieces.push (new_piece c) := by
  rcases h with rfl | ⟨_, _, rfl⟩
  · simp [add_char, Id.run, pure]
  · simp [add_char_push, hc]

private theorem add_char_mark {pieces : Array Piece} (h : Closed pieces) {c : Int} (hc : c ≠ 32) (hq : c ≠ 34)
    (hw : is_word_char c = false) : add_char pieces c = pieces.push (.Mark c) := by
  have hnew : new_piece c = .Mark c := by simp [new_piece, Id.run, pure, hq, hw]
  rcases h with h | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [add_char_fresh h hc, hnew]
  · simp [add_char_push, hw, hnew]
  · simp [add_char_push, is_finished, Id.run, pure, hnew]

/-! ## Strings -/

private theorem lex_quoted {out : Array Int} {before : Array Piece} {r : Reader}
    (h : lex out = before.push (.Quoted r)) (hr : is_finished r = false) (c : Int) :
    lex (out.push c) = before.push (.Quoted (read_char r c)) := by
  rw [lex_push, h, add_char_push]
  simp [hr]

private theorem hex_value_digit (d : Nat) (hd : d < 16) :
    hex_value (if d < 10 then 0x30 + (d : Int) else 0x37 + d) = some (d : Int) := by
  have : ∀ d : Fin 16,
      hex_value (if d.val < 10 then 0x30 + (d.val : Int) else 0x37 + d.val) = some (d.val : Int) := by decide
  exact this ⟨d, hd⟩

private theorem pushHex_spec (code : Nat) (hmax : code ≤ 1114111) (t : Array Int) (before : Array Piece)
    (digits : Nat) (out : Array Int) (h0 : 0 < digits)
    (hr : lex out = before.push (.Quoted (.HexCode t ((code / 16 ^ digits : Nat) : Int) digits))) :
    lex (pushHex out code digits) = before.push (.Quoted (.Inside (t.push code))) := by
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
    have hpush := lex_quoted hr rfl (if d < 10 then 0x30 + (d : Int) else 0x37 + d)
    by_cases hz : left = 0
    · subst hz
      have : ¬ ((code : Int) > 1114111) := by omega
      simp only [pushHex, hpush]
      simp at hval'
      simp [read_char, read_hex, Id.run, pure, hread, hval', this]
    · refine ih _ (by omega) ?_
      rw [hpush]
      generalize code / 16 ^ (left + 1) = q at *
      generalize code / 16 ^ left = q' at *
      have h1 : 1 < (left : Int) + 1 := by omega
      simp [read_char, read_hex, Id.run, pure, hread, hval', h1]

private theorem escapeLetter_spec {ch letter : Int} (h : escapeLetter ch = some letter) (t : Array Int) :
    read_char (.AfterBackslash t) letter = .Inside (t.push ch) := by
  unfold escapeLetter at h
  split at h <;> cases h <;> simp [read_char, read_escape, named_escape, Id.run, pure]

private theorem pushChar_spec {out : Array Int} {before : Array Piece} {t : Array Int}
    (hr : lex out = before.push (.Quoted (.Inside t))) (ch : Int) (h0 : 0 ≤ ch) (hmax : ch ≤ 1114111) :
    lex (pushChar out ch) = before.push (.Quoted (.Inside (t.push ch))) := by
  unfold pushChar
  split
  · rename_i h
    simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    have hprint : is_printable ch = true := by
      have h1 : ch ≠ 8232 := by omega
      have h2 : ch ≠ 8233 := by omega
      have h3 : ch ≠ 65279 := by omega
      simp [is_printable, Id.run, pure, h1, h2, h3, h]
    rw [lex_quoted hr rfl]
    simp [read_char, read_inside, Id.run, pure, hprint, h]
  · have hr1 : lex (out.push 0x5C) = before.push (.Quoted (.AfterBackslash t)) := by
      rw [lex_quoted hr rfl]; simp [read_char, read_inside, Id.run, pure]
    have hnat : ((ch.toNat : Nat) : Int) = ch := Int.toNat_of_nonneg h0
    have hex : ∀ (mark : Int) (digits : Nat), 0 < digits → ch.toNat < 16 ^ digits →
        read_char (.AfterBackslash t) mark = .HexCode t 0 digits →
        lex (pushHex ((out.push 0x5C).push mark) ch.toNat digits) = before.push (.Quoted (.Inside (t.push ch))) := by
      intro mark digits hd hlt hmark
      have := pushHex_spec ch.toNat (by omega) t before digits ((out.push 0x5C).push mark) hd
        (by rw [lex_quoted hr1 rfl, hmark, Nat.div_eq_of_lt hlt]; rfl)
      rwa [hnat] at this
    dsimp only
    split
    · rename_i letter h
      rw [lex_quoted hr1 rfl, escapeLetter_spec h]
    · split
      · exact hex 0x78 2 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])
      · split
        · exact hex 0x75 4 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])
        · exact hex 0x55 8 (by decide) (by omega) (by simp [read_char, read_escape, Id.run, pure])

private theorem pushText_spec {out : Array Int} (hf : Fresh (lex out)) (text : Array Int)
    (hchars : is_text_list text = true) : lex (pushText out text) = (lex out).push (.Quoted (.Finished text)) := by
  have hchars : ∀ c ∈ text.toList, 0 ≤ c ∧ c ≤ 1114111 := by simpa [is_text_list] using hchars
  have hstart : lex (out.push 0x22) = (lex out).push (.Quoted (.Inside #[])) := by
    rw [lex_push, add_char_fresh hf (by decide)]; simp [new_piece, Id.run, pure]
  have loop (l : List Int) (h : ∀ c ∈ l, 0 ≤ c ∧ c ≤ 1114111) (out' t : Array Int)
      (hr : lex out' = (lex out).push (.Quoted (.Inside t))) :
      lex (l.foldl pushChar out') = (lex out).push (.Quoted (.Inside (t ++ l.toArray))) := by
    induction l generalizing out' t with
    | nil => simpa using hr
    | cons c l ih =>
      have hc := h c (by simp)
      simpa using ih (fun d hd => h d (by simp [hd])) _ _ (pushChar_spec hr c hc.1 hc.2)
  have := loop text.toList hchars _ _ hstart
  unfold pushText
  rw [← Array.foldl_toList, lex_quoted this rfl]
  simp [read_char, read_inside, Id.run, pure]


/-! ## Words -/

private def digits (n : Nat) : Array Int := pushNat #[] n

private theorem digits_rec (n : Nat) :
    digits n = if n < 10 then #[0x30 + (n : Int)] else (digits (n / 10)).push (0x30 + (n % 10 : Nat)) := by
  rw [digits, pushNat]; rfl

private theorem pushNat_eq (out : Array Int) (n : Nat) : pushNat out n = out ++ digits n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits_rec, pushNat]
    split
    · simp
    · rw [ih _ (by omega)]; simp

private theorem digits_spec (n : Nat) :
    (∀ c ∈ (digits n).toList, 48 ≤ c ∧ c ≤ 57) ∧
    (digits n).toList.foldl (fun b a => b * 10 + (a - 48)) 0 = (n : Int) ∧
    ∃ c rest, (digits n).toList = c :: rest ∧ (c = 48 → n = 0 ∧ rest = []) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits_rec]
    split
    · refine ⟨by simp; omega, by simp; omega, _, _, rfl, by simp; omega⟩
    · obtain ⟨h1, h2, c, rest, h3, h4⟩ := ih (n / 10) (by omega)
      refine ⟨?_, ?_, c, rest ++ [0x30 + ((n % 10 : Nat) : Int)], by simp [h3], fun h => ?_⟩
      · intro d hd
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h1 d hd
        · omega
      · simp only [Array.toList_push, List.foldl_append, h2, List.foldl_cons, List.foldl_nil]; omega
      · have := (h4 h).1; omega

private theorem read_digits_digits (n : Nat) : read_digits (digits n) = some (n : Int) := by
  obtain ⟨h1, h2, c, rest, h3, h4⟩ := digits_spec n
  have hne : (digits n).toList ≠ [] := by simp [h3]
  have hall : ¬ ∃ a, a ∈ (digits n).toList ∧ (48 ≤ a → 57 < a) := by
    rintro ⟨a, ha, h⟩; have := h1 a ha; omega
  have hzero : ¬ (1 < ((digits n).toList.length : Int) ∧ (digits n).toList[0]?.getD 0 = 48) := by
    rintro ⟨hlen, h⟩
    simp only [h3, List.getElem?_cons_zero, Option.getD_some] at h
    simp [h3, (h4 h).2] at hlen
  generalize digits n = d at *
  obtain ⟨l⟩ := d
  simp only at hne hall hzero h2
  simp [read_digits, Id.run, hne, hall, hzero, h2]
  rfl

private theorem read_word_digits (n : Nat) : read_word (digits n) = some (.Number n) := by
  have hd := read_digits_digits n
  obtain ⟨h1, _, c, rest, h3, _⟩ := digits_spec n
  have hc := h1 c (by simp [h3])
  rcases h : digits n with ⟨l⟩
  simp only [h] at h3 hd
  subst h3
  have : c ≠ 110 ∧ c ≠ 116 ∧ c ≠ 102 ∧ c ≠ 45 := by omega
  simp [read_word, Id.run, pure, this, hd]

private theorem read_word_minus (n : Nat) : read_word (#[0x2D] ++ digits n) = some (.Number (-n)) := by
  have hd := read_digits_digits n
  have hx : (#[0x2D] ++ digits n).extract 1 (#[(0x2D : Int)] ++ digits n).size = digits n := by
    simp [Array.extract_append]
  generalize hw : #[(0x2D : Int)] ++ digits n = w at *
  have h0 : w[0]? = some 0x2D := by rw [← hw]; exact Array.getElem?_append_left (by simp)
  have hne (c : Int) (l : List Int) (hc : c ≠ 0x2D) : ¬ w = (c :: l).toArray := by
    rintro rfl; simp at h0; exact hc h0
  simp [read_word, Id.run, pure, h0, hne, hx, hd]

private theorem lex_word (w : List Int) (hw : ∀ c ∈ w, is_word_char c = true)
    (out : Array Int) (before : Array Piece) (start : Array Int) (h : lex out = before.push (.Word start)) :
    lex (out ++ w.toArray) = before.push (.Word (start ++ w.toArray)) := by
  induction w generalizing out start with
  | nil => simpa using h
  | cons c w ih =>
    have := ih (fun d hd => hw d (by simp [hd])) (out.push c) (start.push c)
      (by rw [lex_push, h, add_char_push]; simp [hw c (by simp)])
    simpa using this

/-! ## Step 2: how the parts change with each piece -/

private def addPiece (parts : Array Part) (piece : Piece) : Array Part := add_part parts (read_piece piece)

private def isOpening (part : Part) : Bool := part == .Sign 91 || part == .Sign 123

@[simp] private theorem sign_beq (a b : Int) : (Part.Sign a == Part.Sign b) = (a == b) := rfl
@[simp] private theorem data_beq (v : Value) (b : Int) : (Part.Data v == Part.Sign b) = false := rfl

@[simp] private theorem isOpening_data (v : Value) : isOpening (.Data v) = false := rfl
@[simp] private theorem isOpening_sign (c : Int) : isOpening (.Sign c) = (c == 91 || c == 123) := rfl

private theorem last_open_eq (parts : Array Part) : last_open parts =
    (List.range' 0 parts.size).foldl
      (fun found (i : Nat) => if isOpening (parts[i]?.getD (.Sign 0)) then (i : Int) else found) (-1) := by
  have h (i : Nat) : ¬ ((i : Int) < 0) := by omega
  simp only [last_open, isOpening]
  simp [h, ← apply_ite (f := fun x : Int => (pure (ForInStep.yield x) : Id _))]

private theorem last_open_push (parts : Array Part) (part : Part) :
    last_open (parts.push part) = if isOpening part then (parts.size : Int) else last_open parts := by
  simp only [last_open_eq, Array.size_push, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add, Array.getElem?_push_size, Option.getD_some]
  split
  · rfl
  · refine List.foldl_rel (r := Eq) rfl fun i hi _ _ h => h ▸ ?_
    have : i < parts.size := by simpa using hi
    simp [Array.getElem?_push, Nat.ne_of_lt this]

private theorem last_open_append (parts : Array Part) (inner : List Part) (h : ∀ p ∈ inner, isOpening p = false) :
    last_open (parts ++ inner.toArray) = last_open parts := by
  induction inner generalizing parts with
  | nil => simp
  | cons p inner ih =>
    have := ih (parts.push p) (fun q hq => h q (by simp [hq]))
    rw [last_open_push, h p (by simp)] at this
    simpa using this

private theorem add_part_data (parts : Array Part) (v : Value) : add_part parts (.Data v) = parts.push (.Data v) := by
  simp [add_part, Id.run, pure]

private theorem add_part_sign (parts : Array Part) (c : Int) (h1 : c ≠ 93) (h2 : c ≠ 125) :
    add_part parts (.Sign c) = parts.push (.Sign c) := by
  simp [add_part, Id.run, pure, h1, h2]

private theorem add_part_close (parts : Array Part) (inner : List Part)
    (h : ∀ p ∈ inner, isOpening p = false) (v : Value) :
    (make_list inner.toArray = some v →
      add_part (parts.push (.Sign 91) ++ inner.toArray) (.Sign 93) = parts.push (.Data v)) ∧
    (make_dict inner.toArray = some v →
      add_part (parts.push (.Sign 123) ++ inner.toArray) (.Sign 125) = parts.push (.Data v)) := by
  have key (c : Int) (hc : isOpening (.Sign c) = true) :
      last_open (parts.push (.Sign c) ++ inner.toArray) = parts.size := by
    rw [last_open_append _ _ h, last_open_push, hc]; rfl
  have hstart : ¬ ((parts.size : Int) < 0) ∧ ((parts.size : Int) + 1).toNat = parts.size + 1 := by omega
  have cut (c : Int) (whole : Array Part) (hw : parts.push (.Sign c) ++ inner.toArray = whole) :
      whole[parts.size]? = some (.Sign c) ∧ whole.extract 0 parts.size = parts ∧
      whole.extract (parts.size + 1) whole.size = inner.toArray := by
    subst hw
    refine ⟨?_, ?_, ?_⟩
    · rw [Array.getElem?_append_left (by simp)]; simp
    · simp [Array.extract_append]
    · simp [Array.extract_append]
  constructor <;> intro hv
  · have hopen := key 91 rfl
    have hcut := cut 91 _ rfl
    generalize parts.push (.Sign 91) ++ inner.toArray = whole at *
    simp [add_part, Id.run, pure, hopen, hstart, hcut, hv]
  · have hopen := key 123 rfl
    have hcut := cut 123 _ rfl
    generalize parts.push (.Sign 123) ++ inner.toArray = whole at *
    simp [add_part, Id.run, pure, hopen, hstart, hcut, hv]

/-- The parts of `a, b, c`. -/
private def listParts : List Value → (first : Bool) → List Part
  | [], _ => []
  | v :: vs, first => (if first then [] else [.Sign 44]) ++ [.Data v] ++ listParts vs false

/-- The parts of `"k": a, "m": b`. -/
private def entryParts : List (Array Int) → List Value → (first : Bool) → List Part
  | k :: ks, v :: vs, first =>
    (if first then [] else [.Sign 44]) ++ [.Data (.Text k), .Sign 58, .Data v] ++ entryParts ks vs false
  | _, _, _ => []

private theorem listParts_closed (vs : List Value) (first : Bool) :
    ∀ p ∈ listParts vs first, isOpening p = false := by
  induction vs generalizing first with
  | nil => simp [listParts]
  | cons v vs ih => cases first <;> simp [listParts] <;> exact ih false

private theorem entryParts_closed (ks : List (Array Int)) (vs : List Value) (first : Bool) :
    ∀ p ∈ entryParts ks vs first, isOpening p = false := by
  induction ks generalizing vs first with
  | nil => simp [entryParts]
  | cons k ks ih => cases vs <;> cases first <;> simp [entryParts] <;> exact ih _ false

private theorem make_list_spec (vs : List Value) : make_list (listParts vs true).toArray = some (.Items ⟨vs⟩) := by
  have loop (f : Part → Array Value × Int × Bool → Id (ForInStep (Array Value × Int × Bool)))
      (h1 : ∀ v acc, f (.Data v) (acc, 0, true) = pure (.yield (acc.push v, 1, true)))
      (h2 : ∀ acc, f (.Sign 44) (acc, 1, true) = pure (.yield (acc, 0, true)))
      (vs : List Value) (first : Bool) (acc : Array Value) :
      forIn (listParts vs first) (acc, (if first then 0 else 1), true) f =
        pure (acc ++ vs.toArray, (if first && vs.isEmpty then 0 else 1), true) := by
    induction vs generalizing first acc with
    | nil => simp [listParts]
    | cons v vs ih =>
      have := ih false (acc.push v)
      cases first <;> simp_all [listParts]
  have empty : listParts vs true = [] ↔ vs = [] := by cases vs <;> simp [listParts]
  have := fun f h1 h2 => loop f h1 h2 vs true #[]
  simp only [ite_true, Bool.true_and] at this
  simp only [make_list, Id.run]
  simp only [List.forIn_toArray]
  rw [this _ (by simp) (by simp)]
  cases vs <;> simp [empty] <;> rfl

private theorem make_dict_spec (ks : List (Array Int)) (vs : List Value) (hlen : ks.length = vs.length) :
    make_dict (entryParts ks vs true).toArray = some (.Entries ⟨ks⟩ ⟨vs⟩) := by
  have loop (f : Part → Array (Array Int) × Array Value × Int × Bool →
        Id (ForInStep (Array (Array Int) × Array Value × Int × Bool)))
      (h0 : ∀ k ks vs, f (.Data (.Text k)) (ks, vs, 0, true) = pure (.yield (ks.push k, vs, 1, true)))
      (h1 : ∀ ks vs, f (.Sign 58) (ks, vs, 1, true) = pure (.yield (ks, vs, 2, true)))
      (h2 : ∀ v ks vs, f (.Data v) (ks, vs, 2, true) = pure (.yield (ks, vs.push v, 3, true)))
      (h3 : ∀ ks vs, f (.Sign 44) (ks, vs, 3, true) = pure (.yield (ks, vs, 0, true)))
      (ks : List (Array Int)) (vs : List Value) (hlen : ks.length = vs.length) (first : Bool)
      (keys : Array (Array Int)) (values : Array Value) :
      forIn (entryParts ks vs first) (keys, values, (if first then 0 else 3), true) f =
        pure (keys ++ ks.toArray, values ++ vs.toArray, (if first && ks.isEmpty then 0 else 3), true) := by
    induction ks generalizing vs first keys values with
    | nil => cases vs <;> simp_all [entryParts]
    | cons k ks ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
        have := ih vs (by simpa using hlen) false (keys.push k) (values.push v)
        cases first <;> simp_all [entryParts]
  have empty : entryParts ks vs true = [] ↔ ks = [] := by
    cases ks <;> cases vs <;> simp_all [entryParts]
  have := fun f h0 h1 h2 h3 => loop f h0 h1 h2 h3 ks vs hlen true #[] #[]
  simp only [ite_true, Bool.true_and] at this
  simp only [make_dict, Id.run]
  simp only [List.forIn_toArray]
  rw [this _ (by simp [is_text, text_of, Id.run, pure]) (by simp) (by simp) (by simp)]
  cases ks <;> simp [empty] <;> rfl


/-! ## The dumper -/

/-- Going from `out` to `out'` adds exactly `parts` to what the reader has built. -/
private def Writes (out out' : Array Int) (parts : List Part) : Prop :=
  Closed (lex out') ∧ ∃ pieces : List Piece, lex out' = lex out ++ pieces.toArray ∧
    ∀ before : Array Part, pieces.foldl addPiece before = before ++ parts.toArray

private theorem Writes.trans {a b c : Array Int} {p q : List Part} (h1 : Writes a b p) (h2 : Writes b c q) :
    Writes a c (p ++ q) := by
  obtain ⟨_, ps, h1, h1'⟩ := h1
  obtain ⟨hc, qs, h2, h2'⟩ := h2
  exact ⟨hc, ps ++ qs, by simp [h1, h2], by simp [h1', h2']⟩

private theorem Writes.piece {out out' : Array Int} {piece : Piece} {v : Value} (hc : Closed (lex out'))
    (h : lex out' = (lex out).push piece) (hv : read_piece piece = .Data v) : Writes out out' [.Data v] :=
  ⟨hc, [piece], by simp [h], by simp [addPiece, hv, add_part_data]⟩

private theorem writes_mark {out : Array Int} (h : Closed (lex out)) (c : Int) (hc : c ∈ [0x5B, 0x7B, 0x2C, 0x3A]) :
    Writes out (out.push c) [.Sign c] ∧ lex (out.push c) = (lex out).push (.Mark c) := by
  have hc : c = 0x5B ∨ c = 0x7B ∨ c = 0x2C ∨ c = 0x3A := by simpa using hc
  have hl : lex (out.push c) = (lex out).push (.Mark c) := by
    rw [lex_push, add_char_mark h (by omega) (by omega) (by rcases hc with rfl | rfl | rfl | rfl <;> decide)]
  refine ⟨⟨hl ▸ Or.inl (fresh_push _ _), [.Mark c], by simp [hl], fun before => ?_⟩, hl⟩
  have : read_piece (.Mark c) = .Sign c := rfl
  simp [addPiece, this, add_part_sign before c (by omega) (by omega)]

/-- `, ` and `: ` leave the reader ready for a new piece. -/
private theorem writes_mark_space {out : Array Int} (h : Closed (lex out)) (c : Int) (hc : c ∈ [0x2C, 0x3A]) :
    Writes out ((out.push c).push 0x20) [.Sign c] ∧ Fresh (lex ((out.push c).push 0x20)) := by
  obtain ⟨⟨h1, h2⟩, hl⟩ := writes_mark h c (by simp at hc ⊢; omega)
  have : lex ((out.push c).push 0x20) = lex (out.push c) := by
    rw [lex_push, hl, add_char_push]; simp at hc ⊢; omega
  exact ⟨⟨this ▸ h1, this ▸ h2⟩, this ▸ hl ▸ fresh_push _ _⟩

private theorem pushComma_spec {out : Array Int} {first : Bool}
    (h : if first then Fresh (lex out) else Closed (lex out)) :
    Writes out (pushComma out first) (if first then [] else [.Sign 44]) ∧ Fresh (lex (pushComma out first)) := by
  cases first
  · exact writes_mark_space h 0x2C (by simp)
  · exact ⟨⟨Or.inl h, [], by simp [pushComma], by simp⟩, h⟩

private theorem writes_text {out : Array Int} (hf : Fresh (lex out)) (text : Array Int) (h : is_text_list text = true) :
    Writes out (pushText out text) [.Data (.Text text)] := by
  have hl := pushText_spec hf text h
  exact .piece (hl ▸ Or.inr (Or.inr ⟨_, _, rfl⟩)) hl rfl

private theorem writes_word {out : Array Int} (hf : Fresh (lex out)) (c : Int) (w : List Int) (v : Value)
    (hw : ∀ d ∈ c :: w, is_word_char d = true) (hc : c ≠ 0x20 ∧ c ≠ 0x22) (hv : read_word (c :: w).toArray = some v) :
    Writes out (out ++ (c :: w).toArray) [.Data v] := by
  have h1 : lex (out.push c) = (lex out).push (.Word #[c]) := by
    rw [lex_push, add_char_fresh hf hc.1]; simp [new_piece, Id.run, pure, hc.2, hw c (by simp)]
  have hl := lex_word w (fun d hd => hw d (by simp [hd])) _ _ _ h1
  have e1 : out ++ (c :: w).toArray = out.push c ++ w.toArray := by simp
  have e2 : (c :: w).toArray = #[c] ++ w.toArray := by simp
  rw [← e1, ← e2] at hl
  exact .piece (hl ▸ Or.inr (Or.inl ⟨_, _, rfl⟩)) hl (by simp [read_piece, Id.run, pure, hv])

private theorem writes_int {out : Array Int} (hf : Fresh (lex out)) (n : Int) :
    Writes out (pushInt out n) [.Data (.Number n)] := by
  have word (m : Nat) : ∀ d ∈ (digits m).toList, is_word_char d = true := by
    intro d hd
    have := (digits_spec m).1 d hd
    simp [is_word_char, this]
  cases n with
  | ofNat m =>
    obtain ⟨h1, _, c, rest, h3, _⟩ := digits_spec m
    have hc := h1 c (by simp [h3])
    have hd : digits m = (c :: rest).toArray := by simp [← h3]
    have hw := word m
    rw [h3] at hw
    have := writes_word hf c rest (.Number m) hw (by omega) (hd ▸ read_word_digits m)
    rwa [← hd, ← pushNat_eq] at this
  | negSucc m =>
    have hd : (0x2D :: (digits (m + 1)).toList).toArray = #[0x2D] ++ digits (m + 1) := by
      apply Array.ext'; simp
    have := writes_word hf 0x2D (digits (m + 1)).toList (.Number (-(m + 1 : Nat)))
      (List.forall_mem_cons.2 ⟨by decide, word (m + 1)⟩) (by decide) (hd ▸ read_word_minus (m + 1))
    have e : out ++ (0x2D :: (digits (m + 1)).toList).toArray = out.push 0x2D ++ digits (m + 1) := by
      rw [hd]; apply Array.ext'; simp
    rw [e, ← pushNat_eq] at this
    exact this

/-- The closing bracket turns the parts in between into one value. -/
private theorem writes_close {out mid : Array Int} {inner : List Part} {v : Value}
    (hinner : ∀ p ∈ inner, isOpening p = false) :
    (Writes out mid (.Sign 91 :: inner) → make_list inner.toArray = some v → Writes out (mid.push 0x5D) [.Data v]) ∧
    (Writes out mid (.Sign 123 :: inner) → make_dict inner.toArray = some v →
      Writes out (mid.push 0x7D) [.Data v]) := by
  have closing (c : Int) (hc : c = 0x5D ∨ c = 0x7D) (hmid : Closed (lex mid)) :
      lex (mid.push c) = (lex mid).push (.Mark c) := by
    rw [lex_push, add_char_mark hmid (by omega) (by omega) (by rcases hc with rfl | rfl <;> decide)]
  have sign (c : Int) : read_piece (.Mark c) = .Sign c := rfl
  have parts (c : Int) (before : Array Part) :
      before ++ (Part.Sign c :: inner).toArray = before.push (.Sign c) ++ inner.toArray := by simp
  constructor
  · rintro ⟨hc, ps, h1, h2⟩ hv
    have hl := closing 0x5D (Or.inl rfl) hc
    refine ⟨hl ▸ Or.inl (fresh_push _ _), ps ++ [.Mark 0x5D], by simp [hl, h1], fun before => ?_⟩
    have := (add_part_close before inner hinner v).1 hv
    rw [List.foldl_append, h2, parts]
    simpa [addPiece, sign] using this
  · rintro ⟨hc, ps, h1, h2⟩ hv
    have hl := closing 0x7D (Or.inr rfl) hc
    refine ⟨hl ▸ Or.inl (fresh_push _ _), ps ++ [.Mark 0x7D], by simp [hl, h1], fun before => ?_⟩
    have := (add_part_close before inner hinner v).2 hv
    rw [List.foldl_append, h2, parts]
    simpa [addPiece, sign] using this

mutual

private theorem pushValue_spec (out : Array Int) (hf : Fresh (lex out)) :
    (v : Value) → loadable v = true → Writes out (pushValue out v) [.Data v]
  | .Null, _ => writes_word hf 0x6E [0x75, 0x6C, 0x6C] .Null (by decide) (by decide) rfl
  | .Flag true, _ => writes_word hf 0x74 [0x72, 0x75, 0x65] (.Flag true) (by decide) (by decide) rfl
  | .Flag false, _ => writes_word hf 0x66 [0x61, 0x6C, 0x73, 0x65] (.Flag false) (by decide) (by decide) rfl
  | .Number n, _ => writes_int hf n
  | .Text text, h => writes_text hf text (by simpa [loadable, Id.run, pure] using h)
  | .Items ⟨items⟩, h => by
    obtain ⟨hopen, hl⟩ := writes_mark (Or.inl hf) 0x5B (by simp)
    have hitems := pushItems_spec (out.push 0x5B) items true (hl ▸ fresh_push _ _)
      (by simpa [loadable, Id.run, pure] using h)
    exact (writes_close (listParts_closed items true)).1 (hopen.trans hitems) (make_list_spec items)
  | .Entries ⟨keys⟩ ⟨values⟩, h => by
    obtain ⟨hopen, hl⟩ := writes_mark (Or.inl hf) 0x7B (by simp)
    have h : (keys.length = values.length ∧ ∀ k ∈ keys, is_text_list k = true) ∧ ∀ v ∈ values, loadable v = true := by
      simp [loadable, Id.run, pure] at h
      exact ⟨⟨by omega, fun k hk => (h.1.2 k hk).1⟩, h.2⟩
    have hentries := pushEntries_spec (out.push 0x7B) keys values true (hl ▸ fresh_push _ _) h.1.1 h.1.2 h.2
    exact (writes_close (entryParts_closed keys values true)).2 (hopen.trans hentries)
      (make_dict_spec keys values h.1.1)

private theorem pushItems_spec (out : Array Int) : (items : List Value) → (first : Bool) →
    (if first then Fresh (lex out) else Closed (lex out)) → (∀ v ∈ items, loadable v = true) →
    Writes out (pushItems out items first) (listParts items first)
  | [], first, h, _ => ⟨by cases first <;> simp_all [pushItems, Closed], [], by simp [pushItems], by simp [listParts]⟩
  | v :: vs, first, h, hv => by
    obtain ⟨hcomma, hf⟩ := pushComma_spec h
    have hvalue := pushValue_spec _ hf v (hv v (by simp))
    have hrest := pushItems_spec _ vs false hvalue.1 (fun w hw => hv w (by simp [hw]))
    simpa [pushItems, listParts] using (hcomma.trans hvalue).trans hrest

private theorem pushEntries_spec (out : Array Int) :
    (keys : List (Array Int)) → (values : List Value) → (first : Bool) →
    (if first then Fresh (lex out) else Closed (lex out)) → keys.length = values.length →
    (∀ k ∈ keys, is_text_list k = true) → (∀ v ∈ values, loadable v = true) →
    Writes out (pushEntries out keys values first) (entryParts keys values first)
  | [], [], first, h, _, _, _ =>
    ⟨by cases first <;> simp_all [pushEntries, Closed], [], by simp [pushEntries], by simp [entryParts]⟩
  | k :: ks, v :: vs, first, h, hlen, hk, hv => by
    obtain ⟨hcomma, hf⟩ := pushComma_spec h
    have hkey := writes_text hf k (hk k (by simp))
    obtain ⟨hcolon, hf⟩ := writes_mark_space hkey.1 0x3A (by simp)
    have hvalue := pushValue_spec _ hf v (hv v (by simp))
    have hrest := pushEntries_spec _ ks vs false hvalue.1 (by simpa using hlen) (fun j hj => hk j (by simp [hj]))
      (fun w hw => hv w (by simp [hw]))
    simpa [pushEntries, entryParts] using (((hcomma.trans hkey).trans hcolon).trans hvalue).trans hrest

end

private theorem read_document_eq {yaml : Array Int} {v : Value} (h : Writes #[] yaml [.Data v]) :
    read_document yaml = some v := by
  obtain ⟨_, ps, h1, h2⟩ := h
  have h1 : split yaml = ps.toArray := by simpa [split_eq, lex] using h1
  have h2 : ps.foldl (fun parts piece => add_part parts (read_piece piece)) #[] = #[.Data v] := h2 #[]
  simp [read_document, Id.run, h1, h2]
  rfl

end Impl

theorem dump_correct (value : Value) (h_pre : GeneratedSpec.dump_pre value) :
    GeneratedSpec.dump_post value (Impl.dump value) :=
  Impl.read_document_eq (Impl.pushValue_spec #[] (Or.inl rfl) value h_pre)
