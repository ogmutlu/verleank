/-!
# FFI.Codec — Kernel-Verified Binary Wire Codec for the Single-`bytes` FFI ABI

Implements total, zero-`partial` binary encoding and decoding over Lean `ByteArray`
supporting:
- `Bool` (1 byte)
- Lossless arbitrary-precision `Nat` and `Int` (fast 8-byte LE 64-bit path + LE base-256 bignum path)
- Length-prefixed UTF-8 `String` (preserves embedded `\x00`)
- Fast packed 64-bit `Array Int` / `Array Nat` with lossless arbitrary-precision fallback
- Generic `Option α` and `Array α` (including `Graph := Array (Array Nat)`)
- Response status envelope (`0x00` ok, `0x03` precondition `ValueError`, `0xFF` protocol error)

Every encoder/decoder pair ships with a kernel-checked round-trip theorem under
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FFI.Codec

def pow2_32 : Nat := 4294967296
def pow2_63 : Nat := 9223372036854775808
def pow2_64 : Nat := 18446744073709551616

@[inline] def fitsI64 (x : Int) : Bool :=
  decide (-(pow2_63 : Int) ≤ x ∧ x < (pow2_63 : Int))

@[inline] def fitsU64 (n : Nat) : Bool :=
  decide (n < pow2_64)

/-- Immutable byte-stream decoder cursor. -/
structure Cursor where
  buf : ByteArray
  pos : Nat

/-- Read one byte from `c`, advancing `pos` by 1. -/
@[inline] def decByte (c : Cursor) : Option (UInt8 × Cursor) :=
  if h : c.pos < c.buf.size then
    some (c.buf.get c.pos h, ⟨c.buf, c.pos + 1⟩)
  else
    none

/-- Read `n` raw bytes from `c` as a `ByteArray`. -/
@[inline] def decBytes (n : Nat) (c : Cursor) : Option (ByteArray × Cursor) :=
  if c.pos + n ≤ c.buf.size then
    some (c.buf.extract c.pos (c.pos + n), ⟨c.buf, c.pos + n⟩)
  else
    none

/-- Verify all request bytes were consumed. -/
@[inline] def ensureEOF (c : Cursor) : Option Unit :=
  if c.pos = c.buf.size then some () else none

/-! ## Fixed-Width Little-Endian Primitives -/

@[inline] def encU32 (acc : ByteArray) (n : Nat) : ByteArray :=
  let b0 : UInt8 := UInt8.ofNat (n % 256)
  let b1 : UInt8 := UInt8.ofNat ((n / 256) % 256)
  let b2 : UInt8 := UInt8.ofNat ((n / 65536) % 256)
  let b3 : UInt8 := UInt8.ofNat ((n / 16777216) % 256)
  (((acc.push b0).push b1).push b2).push b3

@[inline] def decU32 (c : Cursor) : Option (Nat × Cursor) := do
  let (b0, c1) ← decByte c
  let (b1, c2) ← decByte c1
  let (b2, c3) ← decByte c2
  let (b3, c4) ← decByte c3
  some (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat, c4)

@[inline] def encU64Raw (acc : ByteArray) (u : UInt64) : ByteArray :=
  let b0 : UInt8 := u.toUInt8
  let b1 : UInt8 := (u >>> 8).toUInt8
  let b2 : UInt8 := (u >>> 16).toUInt8
  let b3 : UInt8 := (u >>> 24).toUInt8
  let b4 : UInt8 := (u >>> 32).toUInt8
  let b5 : UInt8 := (u >>> 40).toUInt8
  let b6 : UInt8 := (u >>> 48).toUInt8
  let b7 : UInt8 := (u >>> 56).toUInt8
  (((((((acc.push b0).push b1).push b2).push b3).push b4).push b5).push b6).push b7

@[inline] def decU64Raw (c : Cursor) : Option (UInt64 × Cursor) := do
  let (b0, c1) ← decByte c
  let (b1, c2) ← decByte c1
  let (b2, c3) ← decByte c2
  let (b3, c4) ← decByte c3
  let (b4, c5) ← decByte c4
  let (b5, c6) ← decByte c5
  let (b6, c7) ← decByte c6
  let (b7, c8) ← decByte c7
  let u : UInt64 :=
    b0.toUInt64 |||
    (b1.toUInt64 <<< 8) |||
    (b2.toUInt64 <<< 16) |||
    (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) |||
    (b5.toUInt64 <<< 40) |||
    (b6.toUInt64 <<< 48) |||
    (b7.toUInt64 <<< 56)
  some (u, c8)

@[inline] def intToTwosU64 (x : Int) : UInt64 :=
  if x ≥ 0 then UInt64.ofNat x.toNat
  else UInt64.ofNat (pow2_64 - x.natAbs)

@[inline] def twosU64ToInt (u : UInt64) : Int :=
  if u.toNat < pow2_63 then (u.toNat : Int)
  else (u.toNat : Int) - (pow2_64 : Int)

@[inline] def encI64Raw (acc : ByteArray) (x : Int) : ByteArray :=
  encU64Raw acc (intToTwosU64 x)

@[inline] def decI64Raw (c : Cursor) : Option (Int × Cursor) := do
  let (u, c1) ← decU64Raw c
  some (twosU64ToInt u, c1)

/-! ## Arbitrary-Precision `Nat` and `Int` -/

def encNatBytesAux (acc : ByteArray) (n : Nat) : ByteArray :=
  if _h : n = 0 then acc
  else encNatBytesAux (acc.push (UInt8.ofNat (n % 256))) (n / 256)
termination_by n

def decNatBytesLoop (k : Nat) (scale acc : Nat) (c : Cursor) : Option (Nat × Cursor) :=
  match k with
  | 0 => some (acc, c)
  | k' + 1 => do
    let (b, c1) ← decByte c
    decNatBytesLoop k' (scale * 256) (acc + scale * b.toNat) c1

def encNat (acc : ByteArray) (n : Nat) : ByteArray :=
  if n < pow2_64 then
    encU64Raw (acc.push 0) (UInt64.ofNat n)
  else
    let mag := encNatBytesAux ByteArray.empty n
    (encU32 (acc.push 1) mag.size) ++ mag

def decNat (c : Cursor) : Option (Nat × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then
    let (u, c2) ← decU64Raw c1
    some (u.toNat, c2)
  else if tag == 1 then
    let (k, c2) ← decU32 c1
    decNatBytesLoop k 1 0 c2
  else
    none

def encInt (acc : ByteArray) (x : Int) : ByteArray :=
  if -(pow2_63 : Int) ≤ x ∧ x < (pow2_63 : Int) then
    encI64Raw (acc.push 0) x
  else if 0 ≤ x then
    let mag := encNatBytesAux ByteArray.empty x.toNat
    (encU32 (acc.push 1) mag.size) ++ mag
  else
    let mag := encNatBytesAux ByteArray.empty x.natAbs
    (encU32 (acc.push 2) mag.size) ++ mag

def decInt (c : Cursor) : Option (Int × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then
    decI64Raw c1
  else if tag == 1 then
    let (k, c2) ← decU32 c1
    let (m, c3) ← decNatBytesLoop k 1 0 c2
    some ((m : Int), c3)
  else if tag == 2 then
    let (k, c2) ← decU32 c1
    let (m, c3) ← decNatBytesLoop k 1 0 c2
    some (-(m : Int), c3)
  else
    none

/-! ## `Bool`, `String`, `Option`, `Array`, and `Graph` -/

@[inline] def encBool (acc : ByteArray) (b : Bool) : ByteArray :=
  acc.push (if b then 1 else 0)

@[inline] def decBool (c : Cursor) : Option (Bool × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then some (false, c1)
  else if tag == 1 then some (true, c1)
  else none

def encString (acc : ByteArray) (s : String) : ByteArray :=
  let utf8 := s.toUTF8
  (encU32 acc utf8.size) ++ utf8

def decString (c : Cursor) : Option (String × Cursor) := do
  let (n, c1) ← decU32 c
  let (bs, c2) ← decBytes n c1
  let s ← String.fromUTF8? bs
  some (s, c2)

def encOption (encA : ByteArray → α → ByteArray) (acc : ByteArray) : Option α → ByteArray
  | none => acc.push 0
  | some v => encA (acc.push 1) v

def decOption (decA : Cursor → Option (α × Cursor)) (c : Cursor) : Option (Option α × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then
    some (none, c1)
  else if tag == 1 then
    let (v, c2) ← decA c1
    some (some v, c2)
  else
    none

def decRepeatAux (decA : Cursor → Option (α × Cursor))
    (rem : Nat) (acc : Array α) (c : Cursor) : Option (Array α × Cursor) :=
  match rem with
  | 0 => some (acc, c)
  | k + 1 => do
    let (x, c1) ← decA c
    decRepeatAux decA k (acc.push x) c1

def encArray (encA : ByteArray → α → ByteArray) (acc : ByteArray) (xs : Array α) : ByteArray :=
  xs.foldl encA (encU32 acc xs.size)

def decArray (decA : Cursor → Option (α × Cursor)) (c : Cursor) : Option (Array α × Cursor) := do
  let (n, c1) ← decU32 c
  decRepeatAux decA n (Array.emptyWithCapacity n) c1

def encArrayInt (acc : ByteArray) (xs : Array Int) : ByteArray :=
  if xs.all fitsI64 then
    xs.foldl encI64Raw (encU32 (acc.push 0) xs.size)
  else
    xs.foldl encInt (encU32 (acc.push 1) xs.size)

def decArrayInt (c : Cursor) : Option (Array Int × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then
    let (n, c2) ← decU32 c1
    decRepeatAux decI64Raw n (Array.emptyWithCapacity n) c2
  else if tag == 1 then
    let (n, c2) ← decU32 c1
    decRepeatAux decInt n (Array.emptyWithCapacity n) c2
  else
    none

def encArrayNat (acc : ByteArray) (xs : Array Nat) : ByteArray :=
  if xs.all fitsU64 then
    xs.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (acc.push 0) xs.size)
  else
    xs.foldl encNat (encU32 (acc.push 1) xs.size)

def decArrayNat (c : Cursor) : Option (Array Nat × Cursor) := do
  let (tag, c1) ← decByte c
  if tag == 0 then
    let (n, c2) ← decU32 c1
    decRepeatAux (fun cur => do let (u, cur') ← decU64Raw cur; some (u.toNat, cur'))
      n (Array.emptyWithCapacity n) c2
  else if tag == 1 then
    let (n, c2) ← decU32 c1
    decRepeatAux decNat n (Array.emptyWithCapacity n) c2
  else
    none

def encGraph (acc : ByteArray) (adj : Array (Array Nat)) : ByteArray :=
  encArray encArrayNat acc adj

def decGraph (c : Cursor) : Option (Array (Array Nat) × Cursor) :=
  decArray decArrayNat c

@[inline] def encUnit (acc : ByteArray) (_ : Unit) : ByteArray :=
  acc

@[inline] def decUnit (c : Cursor) : Option (Unit × Cursor) :=
  some ((), c)

@[inline] def encProd {α β : Type} (encA : ByteArray → α → ByteArray)
    (encB : ByteArray → β → ByteArray) (acc : ByteArray) (p : α × β) : ByteArray :=
  encB (encA acc p.1) p.2

@[inline] def decProd {α β : Type} (decA : Cursor → Option (α × Cursor))
    (decB : Cursor → Option (β × Cursor)) (c : Cursor) : Option ((α × β) × Cursor) := do
  let (a, c1) ← decA c
  let (b, c2) ← decB c1
  some ((a, b), c2)

/-! ## Response Envelope & FFI Dispatch -/

@[inline] def encOk (payload : ByteArray) : ByteArray :=
  (ByteArray.empty.push 0) ++ payload

@[inline] def encErr (code : UInt8) : ByteArray :=
  ByteArray.empty.push code

@[inline] def encProtocolError (msg : String) : ByteArray :=
  encString (ByteArray.empty.push 255) msg

/-- First status byte of a response envelope (`none` on an empty buffer). -/
@[inline] def respTag (resp : ByteArray) : Option UInt8 :=
  if h : 0 < resp.size then some (resp.get 0 h) else none

@[inline] def dispatch (req : ByteArray) (handler : Cursor → Option ByteArray) : ByteArray :=
  match handler ⟨req, 0⟩ with
  | some out => out
  | none => encProtocolError "verleank FFI binary decode error"

/-! ## Kernel-Verified Round-Trip Soundness Proofs -/

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem byteArray_data_empty : ByteArray.empty.data = #[] := rfl

private theorem byteArray_size_empty : ByteArray.empty.size = 0 := rfl

private theorem byteArray_push_append (pre suf : ByteArray) (b : UInt8) :
    pre.push b ++ suf = pre ++ (ByteArray.empty.push b ++ suf) := by
  apply byteArray_ext_data
  simp only [ByteArray.data_append, ByteArray.data_push, byteArray_data_empty]
  cases pre.data; cases suf.data; simp

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply byteArray_ext_data
  simp only [ByteArray.data_append, Array.append_assoc]

private theorem byteArray_append_empty (a : ByteArray) :
    a ++ ByteArray.empty = a := by
  apply byteArray_ext_data
  simp only [ByteArray.data_append, byteArray_data_empty, Array.append_empty]

private theorem byteArray_size_push (a : ByteArray) (b : UInt8) :
    (a.push b).size = a.size + 1 := by
  simp only [ByteArray.size, ByteArray.data_push, Array.size_push]

private theorem byteArray_size_append (a b : ByteArray) :
    (a ++ b).size = a.size + b.size := by
  simp only [ByteArray.size, ByteArray.data_append, Array.size_append]

private theorem decByte_push_append (pre suf : ByteArray) (b : UInt8) :
    decByte ⟨pre.push b ++ suf, pre.size⟩ = some (b, ⟨pre.push b ++ suf, pre.size + 1⟩) := by
  unfold decByte
  have hlt : pre.size < (pre.push b ++ suf).size := by
    rw [byteArray_size_append, byteArray_size_push]
    omega
  simp only [hlt, ↓reduceDIte]
  congr 1
  congr 1
  change (pre.push b ++ suf).data[pre.size] = b
  simp only [ByteArray.data_append, ByteArray.data_push, ByteArray.size]
  grind

private theorem decBytes_append (pre mid suf : ByteArray) :
    decBytes mid.size ⟨pre ++ mid ++ suf, pre.size⟩ =
      some (mid, ⟨pre ++ mid ++ suf, pre.size + mid.size⟩) := by
  unfold decBytes
  have hle : pre.size + mid.size ≤ (pre ++ mid ++ suf).size := by
    rw [byteArray_size_append, byteArray_size_append]
    omega
  simp only [hle, ↓reduceIte]
  congr 1
  congr 1
  apply byteArray_ext_data
  apply Array.ext
  · have hsz : ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size = mid.size := by
      simp only [ByteArray.size_extract, byteArray_size_append]
      omega
    exact hsz
  · intro i hi1 hi2
    have hlt : i < mid.size := hi2
    have h1 : ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).data[i]'hi1 =
        (pre ++ mid ++ suf).data[pre.size + i]'(by
          simp only [ByteArray.data_append, Array.size_append, ByteArray.size] at hlt ⊢; omega) := by
      have hidx : i < ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size := hi1
      exact ByteArray.getElem_extract (b := pre ++ mid ++ suf)
        (start := pre.size) (stop := pre.size + mid.size) (i := i) hidx
    rw [h1]
    simp only [ByteArray.data_append, ByteArray.size] at hlt ⊢
    grind

private theorem encU32_append (acc : ByteArray) (n : Nat) :
    encU32 acc n = acc ++ encU32 ByteArray.empty n := by
  unfold encU32
  apply byteArray_ext_data
  simp only [ByteArray.data_append, ByteArray.data_push, byteArray_data_empty]
  cases acc.data; simp

private theorem encU32_size (acc : ByteArray) (n : Nat) :
    (encU32 acc n).size = acc.size + 4 := by
  unfold encU32
  simp only [byteArray_size_push]

theorem decU32_encU32 (pre suf : ByteArray) (n : Nat) (hn : n < pow2_32) :
    decU32 ⟨encU32 pre n ++ suf, pre.size⟩ =
      some (n, ⟨encU32 pre n ++ suf, pre.size + 4⟩) := by
  unfold encU32 decU32
  dsimp only
  let b0 := UInt8.ofNat (n % 256)
  let b1 := UInt8.ofNat ((n / 256) % 256)
  let b2 := UInt8.ofNat ((n / 65536) % 256)
  let b3 := UInt8.ofNat ((n / 16777216) % 256)
  let buf := (((pre.push b0).push b1).push b2).push b3 ++ suf
  have hstep : ∀ (k : Nat) (hk : k < 4),
      decByte ⟨buf, pre.size + k⟩ =
        some (match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3, ⟨buf, pre.size + k + 1⟩) := by
    intro k hk
    unfold decByte
    have hlt : pre.size + k < buf.size := by
      simp only [buf, byteArray_size_append, byteArray_size_push]; omega
    simp only [hlt, ↓reduceDIte]
    congr 1; congr 1
    change buf.data[pre.size + k] = _
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;>
      (simp only [buf, ByteArray.data_append, ByteArray.data_push, ByteArray.size]; grind)
  have h0 := hstep 0 (by omega)
  have h1 := hstep 1 (by omega)
  have h2 := hstep 2 (by omega)
  have h3 := hstep 3 (by omega)
  simp only [Nat.add_zero] at h0
  change (do
    let (x0, c1) ← decByte ⟨buf, pre.size⟩
    let (x1, c2) ← decByte c1
    let (x2, c3) ← decByte c2
    let (x3, c4) ← decByte c3
    some (x0.toNat + 256 * x1.toNat + 65536 * x2.toNat + 16777216 * x3.toNat, c4)) =
    some (n, ⟨buf, pre.size + 4⟩)
  simp only [Bind.bind, Option.bind, h0, h1, h2, h3]
  congr 1; congr 1
  simp only [b0, b1, b2, b3, UInt8.toNat_ofNat', pow2_32] at *
  omega

private theorem encU64Raw_append (acc : ByteArray) (u : UInt64) :
    encU64Raw acc u = acc ++ encU64Raw ByteArray.empty u := by
  unfold encU64Raw
  apply byteArray_ext_data
  simp only [ByteArray.data_append, ByteArray.data_push, byteArray_data_empty]
  cases acc.data; simp

private theorem encU64Raw_size (acc : ByteArray) (u : UInt64) :
    (encU64Raw acc u).size = acc.size + 8 := by
  unfold encU64Raw
  simp only [byteArray_size_push]

private theorem byte_lane_bit (v : BitVec 64) (k i : Nat) (hk : k < 64) (hi : i < 64) :
    ((BitVec.setWidth 64 (BitVec.setWidth 8 (v >>> k))) <<< k).getLsbD i =
      (decide (k ≤ i ∧ i < k + 8) && v.getLsbD i) := by
  have hk_lt : k ≤ i → i - k < 64 := fun _ => by omega
  by_cases h1 : k ≤ i
  · by_cases h2 : i < k + 8
    · have hsub : i - k < 8 := by omega
      have hadd : k + (i - k) = i := by omega
      simp [hi, h1, h2, hsub, hadd, hk_lt h1]
    · have hsub : ¬(i - k < 8) := by omega
      simp [hi, h1, h2, hsub, hk_lt h1]
  · have hlt : i < k := by omega
    simp [hi, h1, hlt]

private theorem u64_reassemble (u : UInt64) :
    (u.toUInt8).toUInt64 |||
    ((u >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((u >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((u >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((u >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((u >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((u >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((u >>> 56).toUInt8.toUInt64 <<< 56) = u := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_or,
    UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have hm8 : (8#64 % 64).toNat = 8 := rfl
  have hm16 : (16#64 % 64).toNat = 16 := rfl
  have hm24 : (24#64 % 64).toNat = 24 := rfl
  have hm32 : (32#64 % 64).toNat = 32 := rfl
  have hm40 : (40#64 % 64).toNat = 40 := rfl
  have hm48 : (48#64 % 64).toNat = 48 := rfl
  have hm56 : (56#64 % 64).toNat = 56 := rfl
  rw [hm8, hm16, hm24, hm32, hm40, hm48, hm56]
  rw [byte_lane_bit u.toBitVec 8 i (by omega) hi,
      byte_lane_bit u.toBitVec 16 i (by omega) hi,
      byte_lane_bit u.toBitVec 24 i (by omega) hi,
      byte_lane_bit u.toBitVec 32 i (by omega) hi,
      byte_lane_bit u.toBitVec 40 i (by omega) hi,
      byte_lane_bit u.toBitVec 48 i (by omega) hi,
      byte_lane_bit u.toBitVec 56 i (by omega) hi]
  have h0 : (BitVec.setWidth 64 (BitVec.setWidth 8 u.toBitVec)).getLsbD i =
      (decide (i < 8) && u.toBitVec.getLsbD i) := by
    simp [hi]
  rw [h0]
  have hcases :
      i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h <;> grind

private theorem decByte_of_push_suffix (p q : ByteArray) (b : UInt8) (pos : Nat) (hpos : pos = p.size) :
    decByte ⟨p.push b ++ q, pos⟩ = some (b, ⟨p.push b ++ q, pos + 1⟩) := by
  subst hpos
  exact decByte_push_append p q b

theorem decU64Raw_encU64Raw (pre suf : ByteArray) (u : UInt64) :
    decU64Raw ⟨encU64Raw pre u ++ suf, pre.size⟩ =
      some (u, ⟨encU64Raw pre u ++ suf, pre.size + 8⟩) := by
  unfold encU64Raw decU64Raw
  dsimp only
  let b0 := u.toUInt8
  let b1 := (u >>> 8).toUInt8
  let b2 := (u >>> 16).toUInt8
  let b3 := (u >>> 24).toUInt8
  let b4 := (u >>> 32).toUInt8
  let b5 := (u >>> 40).toUInt8
  let b6 := (u >>> 48).toUInt8
  let b7 := (u >>> 56).toUInt8
  let p0 := pre
  let p1 := p0.push b0
  let p2 := p1.push b1
  let p3 := p2.push b2
  let p4 := p3.push b3
  let p5 := p4.push b4
  let p6 := p5.push b5
  let p7 := p6.push b6
  let buf := p7.push b7 ++ suf
  have hs1 : p1.size = pre.size + 1 := byteArray_size_push ..
  have hs2 : p2.size = pre.size + 2 := by rw [byteArray_size_push, hs1]
  have hs3 : p3.size = pre.size + 3 := by rw [byteArray_size_push, hs2]
  have hs4 : p4.size = pre.size + 4 := by rw [byteArray_size_push, hs3]
  have hs5 : p5.size = pre.size + 5 := by rw [byteArray_size_push, hs4]
  have hs6 : p6.size = pre.size + 6 := by rw [byteArray_size_push, hs5]
  have hs7 : p7.size = pre.size + 7 := by rw [byteArray_size_push, hs6]
  have h7 : decByte ⟨buf, pre.size + 7⟩ = some (b7, ⟨buf, pre.size + 8⟩) :=
    decByte_of_push_suffix p7 suf b7 (pre.size + 7) hs7.symm
  have hb6 : buf = p6.push b6 ++ (ByteArray.empty.push b7 ++ suf) := byteArray_push_append p7 suf b7
  have h6 : decByte ⟨buf, pre.size + 6⟩ = some (b6, ⟨buf, pre.size + 7⟩) := by
    rw [hb6]; exact decByte_of_push_suffix p6 _ b6 (pre.size + 6) hs6.symm
  have hb5 : buf = p5.push b5 ++ (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf)) := by
    rw [hb6]; exact byteArray_push_append p6 _ b6
  have h5 : decByte ⟨buf, pre.size + 5⟩ = some (b5, ⟨buf, pre.size + 6⟩) := by
    rw [hb5]; exact decByte_of_push_suffix p5 _ b5 (pre.size + 5) hs5.symm
  have hb4 : buf = p4.push b4 ++ (ByteArray.empty.push b5 ++
      (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf))) := by
    rw [hb5]; exact byteArray_push_append p5 _ b5
  have h4 : decByte ⟨buf, pre.size + 4⟩ = some (b4, ⟨buf, pre.size + 5⟩) := by
    rw [hb4]; exact decByte_of_push_suffix p4 _ b4 (pre.size + 4) hs4.symm
  have hb3 : buf = p3.push b3 ++ (ByteArray.empty.push b4 ++ (ByteArray.empty.push b5 ++
      (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf)))) := by
    rw [hb4]; exact byteArray_push_append p4 _ b4
  have h3 : decByte ⟨buf, pre.size + 3⟩ = some (b3, ⟨buf, pre.size + 4⟩) := by
    rw [hb3]; exact decByte_of_push_suffix p3 _ b3 (pre.size + 3) hs3.symm
  have hb2 : buf = p2.push b2 ++ (ByteArray.empty.push b3 ++ (ByteArray.empty.push b4 ++
      (ByteArray.empty.push b5 ++ (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf))))) := by
    rw [hb3]; exact byteArray_push_append p3 _ b3
  have h2 : decByte ⟨buf, pre.size + 2⟩ = some (b2, ⟨buf, pre.size + 3⟩) := by
    rw [hb2]; exact decByte_of_push_suffix p2 _ b2 (pre.size + 2) hs2.symm
  have hb1 : buf = p1.push b1 ++ (ByteArray.empty.push b2 ++ (ByteArray.empty.push b3 ++
      (ByteArray.empty.push b4 ++ (ByteArray.empty.push b5 ++
      (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf)))))) := by
    rw [hb2]; exact byteArray_push_append p2 _ b2
  have h1 : decByte ⟨buf, pre.size + 1⟩ = some (b1, ⟨buf, pre.size + 2⟩) := by
    rw [hb1]; exact decByte_of_push_suffix p1 _ b1 (pre.size + 1) hs1.symm
  have hb0 : buf = p0.push b0 ++ (ByteArray.empty.push b1 ++ (ByteArray.empty.push b2 ++
      (ByteArray.empty.push b3 ++ (ByteArray.empty.push b4 ++ (ByteArray.empty.push b5 ++
      (ByteArray.empty.push b6 ++ (ByteArray.empty.push b7 ++ suf))))))) := by
    rw [hb1]; exact byteArray_push_append p1 _ b1
  have h0 : decByte ⟨buf, pre.size⟩ = some (b0, ⟨buf, pre.size + 1⟩) := by
    rw [hb0]; exact decByte_of_push_suffix p0 _ b0 pre.size rfl
  change (do
    let (x0, c1) ← decByte ⟨buf, pre.size⟩
    let (x1, c2) ← decByte c1
    let (x2, c3) ← decByte c2
    let (x3, c4) ← decByte c3
    let (x4, c5) ← decByte c4
    let (x5, c6) ← decByte c5
    let (x6, c7) ← decByte c6
    let (x7, c8) ← decByte c7
    some (x0.toUInt64 ||| (x1.toUInt64 <<< 8) ||| (x2.toUInt64 <<< 16) |||
      (x3.toUInt64 <<< 24) ||| (x4.toUInt64 <<< 32) ||| (x5.toUInt64 <<< 40) |||
      (x6.toUInt64 <<< 48) ||| (x7.toUInt64 <<< 56), c8)) = some (u, ⟨buf, pre.size + 8⟩)
  simp only [Bind.bind, Option.bind, h0, h1, h2, h3, h4, h5, h6, h7]
  congr 1; congr 1
  exact u64_reassemble u

theorem twosU64ToInt_intToTwosU64 (x : Int) (hlo : -(pow2_63 : Int) ≤ x) (hhi : x < (pow2_63 : Int)) :
    twosU64ToInt (intToTwosU64 x) = x := by
  unfold twosU64ToInt intToTwosU64
  by_cases hnonneg : x ≥ 0
  · simp only [hnonneg, ↓reduceIte]
    have hnat : (UInt64.ofNat x.toNat).toNat = x.toNat := by
      rw [UInt64.toNat_ofNat']
      simp only [pow2_63] at hhi
      omega
    have hlt : x.toNat < pow2_63 := by simp only [pow2_63] at hhi ⊢; omega
    simp only [hnat, hlt, ↓reduceIte]
    omega
  · simp only [hnonneg, ↓reduceIte]
    have hnat : (UInt64.ofNat (pow2_64 - x.natAbs)).toNat = pow2_64 - x.natAbs := by
      rw [UInt64.toNat_ofNat']
      simp only [pow2_63, pow2_64] at hlo ⊢
      omega
    have hnlt : ¬(pow2_64 - x.natAbs < pow2_63) := by
      simp only [pow2_63, pow2_64] at hlo ⊢; omega
    simp only [hnat, hnlt, ↓reduceIte]
    simp only [pow2_63, pow2_64] at hlo ⊢
    omega

theorem decI64Raw_encI64Raw (pre suf : ByteArray) (x : Int)
    (hlo : -(pow2_63 : Int) ≤ x) (hhi : x < (pow2_63 : Int)) :
    decI64Raw ⟨encI64Raw pre x ++ suf, pre.size⟩ =
      some (x, ⟨encI64Raw pre x ++ suf, pre.size + 8⟩) := by
  unfold encI64Raw decI64Raw
  simp only [Bind.bind, Option.bind, decU64Raw_encU64Raw]
  rw [twosU64ToInt_intToTwosU64 x hlo hhi]

private theorem encI64Raw_append (acc : ByteArray) (x : Int) :
    encI64Raw acc x = acc ++ encI64Raw ByteArray.empty x :=
  encU64Raw_append acc (intToTwosU64 x)

private theorem encI64Raw_size (acc : ByteArray) (x : Int) :
    (encI64Raw acc x).size = acc.size + 8 :=
  encU64Raw_size acc (intToTwosU64 x)

private theorem encNatBytesAux_append (acc : ByteArray) (n : Nat) :
    encNatBytesAux acc n = acc ++ encNatBytesAux ByteArray.empty n := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold encNatBytesAux
    split
    · symm; exact byteArray_append_empty acc
    · rename_i hne
      have hlt : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega)
      rw [ih (n / 256) hlt (acc.push _), ih (n / 256) hlt (ByteArray.empty.push _)]
      rw [byteArray_push_append]

private theorem decNatBytesLoop_encNatBytesAux (n : Nat) (pre suf : ByteArray) (scale acc : Nat) :
    decNatBytesLoop (encNatBytesAux ByteArray.empty n).size scale acc
        ⟨pre ++ encNatBytesAux ByteArray.empty n ++ suf, pre.size⟩ =
      some (acc + scale * n,
        ⟨pre ++ encNatBytesAux ByteArray.empty n ++ suf,
          pre.size + (encNatBytesAux ByteArray.empty n).size⟩) := by
  induction n using Nat.strongRecOn generalizing pre scale acc with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      have he : encNatBytesAux ByteArray.empty 0 = ByteArray.empty := by
        unfold encNatBytesAux; simp
      rw [he, byteArray_size_empty]
      simp only [decNatBytesLoop, Nat.mul_zero, Nat.add_zero]
    · have hlt : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      let b : UInt8 := UInt8.ofNat (n % 256)
      have hunf : encNatBytesAux ByteArray.empty n =
          ByteArray.empty.push b ++ encNatBytesAux ByteArray.empty (n / 256) := by
        conv => lhs; unfold encNatBytesAux
        simp only [h0, ↓reduceDIte]
        exact encNatBytesAux_append (ByteArray.empty.push b) (n / 256)
      have hsz : (encNatBytesAux ByteArray.empty n).size =
          (encNatBytesAux ByteArray.empty (n / 256)).size + 1 := by
        rw [hunf, byteArray_size_append, byteArray_size_push, byteArray_size_empty]
        omega
      have hbuf : pre ++ encNatBytesAux ByteArray.empty n ++ suf =
          pre.push b ++ encNatBytesAux ByteArray.empty (n / 256) ++ suf := by
        rw [hunf]
        rw [byteArray_append_assoc, byteArray_append_assoc, ← byteArray_push_append, ← byteArray_append_assoc]
      rw [hsz, decNatBytesLoop, hbuf]
      have hbyte : decByte ⟨pre.push b ++ encNatBytesAux ByteArray.empty (n / 256) ++ suf, pre.size⟩ =
          some (b, ⟨pre.push b ++ encNatBytesAux ByteArray.empty (n / 256) ++ suf, (pre.push b).size⟩) := by
        rw [byteArray_append_assoc, decByte_push_append, ← byteArray_append_assoc, byteArray_size_push]
      simp only [Bind.bind, Option.bind, hbyte]
      rw [ih (n / 256) hlt (pre.push b) (scale * 256) (acc + scale * b.toNat)]
      have hb : b.toNat = n % 256 := by
        simp only [b, UInt8.toNat_ofNat']
        exact Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))
      have hval : acc + scale * b.toNat + scale * 256 * (n / 256) = acc + scale * n := by
        rw [hb]
        have hdiv : n % 256 + 256 * (n / 256) = n := by omega
        calc acc + scale * (n % 256) + scale * 256 * (n / 256)
            = acc + scale * (n % 256 + 256 * (n / 256)) := by
              rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
          _ = acc + scale * n := by rw [hdiv]
      have hpos : (pre.push b).size + (encNatBytesAux ByteArray.empty (n / 256)).size =
          pre.size + ((encNatBytesAux ByteArray.empty (n / 256)).size + 1) := by
        rw [byteArray_size_push]
        omega
      rw [hval, hpos]

private theorem encNat_append (acc : ByteArray) (n : Nat) :
    encNat acc n = acc ++ encNat ByteArray.empty n := by
  unfold encNat
  by_cases hsmall : n < pow2_64
  · simp only [hsmall, ↓reduceIte]
    rw [encU64Raw_append (acc.push 0), encU64Raw_append (ByteArray.empty.push 0)]
    rw [byteArray_push_append]
  · simp only [hsmall, ↓reduceIte]
    rw [encU32_append (acc.push 1), encU32_append (ByteArray.empty.push 1)]
    rw [byteArray_append_assoc, byteArray_append_assoc, byteArray_push_append]

theorem decNat_encNat (pre suf : ByteArray) (n : Nat)
    (hsize : (encNatBytesAux ByteArray.empty n).size < pow2_32) :
    decNat ⟨encNat pre n ++ suf, pre.size⟩ =
      some (n, ⟨encNat pre n ++ suf, (encNat pre n).size⟩) := by
  unfold encNat decNat
  by_cases hsmall : n < pow2_64
  · simp only [hsmall, ↓reduceIte]
    have hbuf : encU64Raw (pre.push 0) (UInt64.ofNat n) ++ suf =
        pre.push 0 ++ (encU64Raw ByteArray.empty (UInt64.ofNat n) ++ suf) := by
      rw [encU64Raw_append, byteArray_append_assoc]
    have htag : decByte ⟨encU64Raw (pre.push 0) (UInt64.ofNat n) ++ suf, pre.size⟩ =
        some (0, ⟨encU64Raw (pre.push 0) (UInt64.ofNat n) ++ suf, (pre.push 0).size⟩) := by
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    simp only [Bind.bind, Option.bind, htag, beq_self_eq_true, ↓reduceIte,
      decU64Raw_encU64Raw, encU64Raw_size]
    have hto : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsmall
    rw [hto]
  · simp only [hsmall, ↓reduceIte]
    have hbuf : encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size ++
          encNatBytesAux ByteArray.empty n ++ suf =
        pre.push 1 ++ (encU32 ByteArray.empty (encNatBytesAux ByteArray.empty n).size ++
          (encNatBytesAux ByteArray.empty n ++ suf)) := by
      rw [encU32_append, byteArray_append_assoc, byteArray_append_assoc]
    have htag : decByte ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size ++
          encNatBytesAux ByteArray.empty n ++ suf, pre.size⟩ =
        some (1, ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size ++
          encNatBytesAux ByteArray.empty n ++ suf, (pre.push 1).size⟩) := by
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    have hlen : decU32 ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size ++
          encNatBytesAux ByteArray.empty n ++ suf, (pre.push 1).size⟩ =
        some ((encNatBytesAux ByteArray.empty n).size,
          ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size ++
            encNatBytesAux ByteArray.empty n ++ suf,
            (encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size).size⟩) := by
      rw [byteArray_append_assoc,
        decU32_encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n ++ suf)
          (encNatBytesAux ByteArray.empty n).size hsize,
        ← byteArray_append_assoc, encU32_size]
    have hne : ((1 : UInt8) == 0) = false := rfl
    have heq1 : ((1 : UInt8) == 1) = true := rfl
    simp only [Bind.bind, Option.bind, htag, hne, Bool.false_eq_true, ↓reduceIte, heq1, hlen]
    rw [decNatBytesLoop_encNatBytesAux n (encU32 (pre.push 1) (encNatBytesAux ByteArray.empty n).size) suf 1 0]
    simp only [Nat.zero_add, Nat.one_mul, byteArray_size_append]

private theorem encInt_append (acc : ByteArray) (x : Int) :
    encInt acc x = acc ++ encInt ByteArray.empty x := by
  unfold encInt
  by_cases hsmall : -(pow2_63 : Int) ≤ x ∧ x < (pow2_63 : Int)
  · simp only [hsmall, and_self, ↓reduceIte]
    rw [encI64Raw_append (acc.push 0), encI64Raw_append (ByteArray.empty.push 0)]
    rw [byteArray_push_append]
  · simp only [hsmall, ↓reduceIte]
    by_cases hnonneg : 0 ≤ x
    · simp only [hnonneg, ↓reduceIte]
      rw [encU32_append (acc.push 1), encU32_append (ByteArray.empty.push 1)]
      rw [byteArray_append_assoc, byteArray_append_assoc, byteArray_push_append]
    · simp only [hnonneg, ↓reduceIte]
      rw [encU32_append (acc.push 2), encU32_append (ByteArray.empty.push 2)]
      rw [byteArray_append_assoc, byteArray_append_assoc, byteArray_push_append]

theorem decInt_encInt (pre suf : ByteArray) (x : Int)
    (hpos_sz : (encNatBytesAux ByteArray.empty x.toNat).size < pow2_32)
    (hneg_sz : (encNatBytesAux ByteArray.empty x.natAbs).size < pow2_32) :
    decInt ⟨encInt pre x ++ suf, pre.size⟩ =
      some (x, ⟨encInt pre x ++ suf, (encInt pre x).size⟩) := by
  unfold encInt decInt
  by_cases hsmall : -(pow2_63 : Int) ≤ x ∧ x < (pow2_63 : Int)
  · simp only [hsmall, and_self, ↓reduceIte]
    have hbuf : encI64Raw (pre.push 0) x ++ suf =
        pre.push 0 ++ (encI64Raw ByteArray.empty x ++ suf) := by
      rw [encI64Raw_append, byteArray_append_assoc]
    have htag : decByte ⟨encI64Raw (pre.push 0) x ++ suf, pre.size⟩ =
        some (0, ⟨encI64Raw (pre.push 0) x ++ suf, (pre.push 0).size⟩) := by
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    simp only [Bind.bind, Option.bind, htag, beq_self_eq_true, ↓reduceIte,
      decI64Raw_encI64Raw (pre.push 0) suf x hsmall.1 hsmall.2, encI64Raw_size]
  · simp only [hsmall, ↓reduceIte]
    by_cases hnonneg : 0 ≤ x
    · simp only [hnonneg, ↓reduceIte]
      have hbuf : encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size ++
            encNatBytesAux ByteArray.empty x.toNat ++ suf =
          pre.push 1 ++ (encU32 ByteArray.empty (encNatBytesAux ByteArray.empty x.toNat).size ++
            (encNatBytesAux ByteArray.empty x.toNat ++ suf)) := by
        rw [encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      have htag : decByte ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size ++
            encNatBytesAux ByteArray.empty x.toNat ++ suf, pre.size⟩ =
          some (1, ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size ++
            encNatBytesAux ByteArray.empty x.toNat ++ suf, (pre.push 1).size⟩) := by
        rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
      have hlen : decU32 ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size ++
            encNatBytesAux ByteArray.empty x.toNat ++ suf, (pre.push 1).size⟩ =
          some ((encNatBytesAux ByteArray.empty x.toNat).size,
            ⟨encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size ++
              encNatBytesAux ByteArray.empty x.toNat ++ suf,
              (encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size).size⟩) := by
        rw [byteArray_append_assoc,
          decU32_encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat ++ suf)
            (encNatBytesAux ByteArray.empty x.toNat).size hpos_sz,
          ← byteArray_append_assoc, encU32_size]
      have hne0 : ((1 : UInt8) == 0) = false := rfl
      have heq1 : ((1 : UInt8) == 1) = true := rfl
      simp only [Bind.bind, Option.bind, htag, hne0, Bool.false_eq_true, ↓reduceIte, heq1, hlen]
      rw [decNatBytesLoop_encNatBytesAux x.toNat
        (encU32 (pre.push 1) (encNatBytesAux ByteArray.empty x.toNat).size) suf 1 0]
      simp only [Nat.zero_add, Nat.one_mul, byteArray_size_append]
      congr 1; congr 1; omega
    · simp only [hnonneg, ↓reduceIte]
      have hbuf : encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size ++
            encNatBytesAux ByteArray.empty x.natAbs ++ suf =
          pre.push 2 ++ (encU32 ByteArray.empty (encNatBytesAux ByteArray.empty x.natAbs).size ++
            (encNatBytesAux ByteArray.empty x.natAbs ++ suf)) := by
        rw [encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      have htag : decByte ⟨encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size ++
            encNatBytesAux ByteArray.empty x.natAbs ++ suf, pre.size⟩ =
          some (2, ⟨encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size ++
            encNatBytesAux ByteArray.empty x.natAbs ++ suf, (pre.push 2).size⟩) := by
        rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
      have hlen : decU32 ⟨encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size ++
            encNatBytesAux ByteArray.empty x.natAbs ++ suf, (pre.push 2).size⟩ =
          some ((encNatBytesAux ByteArray.empty x.natAbs).size,
            ⟨encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size ++
              encNatBytesAux ByteArray.empty x.natAbs ++ suf,
              (encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size).size⟩) := by
        rw [byteArray_append_assoc,
          decU32_encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs ++ suf)
            (encNatBytesAux ByteArray.empty x.natAbs).size hneg_sz,
          ← byteArray_append_assoc, encU32_size]
      have hne0 : ((2 : UInt8) == 0) = false := rfl
      have hne1 : ((2 : UInt8) == 1) = false := rfl
      have heq2 : ((2 : UInt8) == 2) = true := rfl
      simp only [Bind.bind, Option.bind, htag, hne0, hne1, Bool.false_eq_true, ↓reduceIte, heq2, hlen]
      rw [decNatBytesLoop_encNatBytesAux x.natAbs
        (encU32 (pre.push 2) (encNatBytesAux ByteArray.empty x.natAbs).size) suf 1 0]
      simp only [Nat.zero_add, Nat.one_mul, byteArray_size_append]
      congr 1; congr 1; omega

theorem decBool_encBool (pre suf : ByteArray) (b : Bool) :
    decBool ⟨encBool pre b ++ suf, pre.size⟩ =
      some (b, ⟨encBool pre b ++ suf, (encBool pre b).size⟩) := by
  cases b <;>
    simp [encBool, decBool, decByte_push_append]

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  have hvalid : ByteArray.IsValidUTF8 s.toUTF8 := s.isValidUTF8
  simp only [hvalid, ↓reduceDIte]
  cases s
  rfl

theorem decString_encString (pre suf : ByteArray) (s : String) (hsz : s.toUTF8.size < pow2_32) :
    decString ⟨encString pre s ++ suf, pre.size⟩ =
      some (s, ⟨encString pre s ++ suf, (encString pre s).size⟩) := by
  unfold encString decString
  dsimp only
  have hlen : decU32 ⟨encU32 pre s.toUTF8.size ++ s.toUTF8 ++ suf, pre.size⟩ =
      some (s.toUTF8.size, ⟨encU32 pre s.toUTF8.size ++ s.toUTF8 ++ suf, (encU32 pre s.toUTF8.size).size⟩) := by
    rw [byteArray_append_assoc, decU32_encU32 pre (s.toUTF8 ++ suf) s.toUTF8.size hsz,
      ← byteArray_append_assoc, encU32_size]
  simp only [Bind.bind, Option.bind, hlen]
  rw [decBytes_append (encU32 pre s.toUTF8.size) s.toUTF8 suf]
  simp only [fromUTF8?_toUTF8, byteArray_size_append]

theorem decOption_encOption
    (encA : ByteArray → α → ByteArray) (decA : Cursor → Option (α × Cursor))
    (pre suf : ByteArray) (opt : Option α)
    (hA : ∀ v, opt = some v →
      (∃ enc_v, encA (pre.push 1) v = pre.push 1 ++ enc_v) ∧
      decA ⟨encA (pre.push 1) v ++ suf, (pre.push 1).size⟩ =
        some (v, ⟨encA (pre.push 1) v ++ suf, (encA (pre.push 1) v).size⟩)) :
    decOption decA ⟨encOption encA pre opt ++ suf, pre.size⟩ =
      some (opt, ⟨encOption encA pre opt ++ suf, (encOption encA pre opt).size⟩) := by
  cases opt with
  | none =>
    simp [encOption, decOption, decByte_push_append]
  | some v =>
    obtain ⟨⟨enc_v, henc⟩, hdec⟩ := hA v rfl
    unfold encOption decOption
    have htag : decByte ⟨encA (pre.push 1) v ++ suf, pre.size⟩ =
        some (1, ⟨encA (pre.push 1) v ++ suf, (pre.push 1).size⟩) := by
      rw [henc, byteArray_append_assoc, decByte_push_append, ← byteArray_append_assoc, byteArray_size_push]
    have hne0 : ((1 : UInt8) == 0) = false := rfl
    have heq1 : ((1 : UInt8) == 1) = true := rfl
    simp only [Bind.bind, Option.bind, htag, hne0, Bool.false_eq_true, ↓reduceIte, heq1, hdec]

private theorem list_foldl_append
    (encA : ByteArray → α → ByteArray) (xs : List α)
    (hAppend : ∀ (p : ByteArray) (x : α), x ∈ xs → encA p x = p ++ encA ByteArray.empty x) :
    ∀ (p : ByteArray), xs.foldl encA p = p ++ xs.foldl encA ByteArray.empty := by
  induction xs with
  | nil =>
    intro p; symm; exact byteArray_append_empty p
  | cons y ys ihy =>
    intro p
    simp only [List.foldl_cons]
    have hys := ihy (fun q z hz => hAppend q z (List.mem_cons_of_mem y hz))
    rw [hys (encA p y), hys (encA ByteArray.empty y)]
    rw [hAppend p y (List.mem_cons_self ..), byteArray_append_assoc]

private theorem decRepeatAux_foldl
    (encA : ByteArray → α → ByteArray) (decA : Cursor → Option (α × Cursor))
    (xs : List α)
    (hStep : ∀ (p s : ByteArray) (x : α), x ∈ xs →
      decA ⟨encA p x ++ s, p.size⟩ = some (x, ⟨encA p x ++ s, (encA p x).size⟩))
    (hAppend : ∀ (p : ByteArray) (x : α), x ∈ xs →
      encA p x = p ++ encA ByteArray.empty x)
    (pre suf : ByteArray) (acc : Array α) :
    decRepeatAux decA xs.length acc ⟨xs.foldl encA pre ++ suf, pre.size⟩ =
      some (acc ++ xs.toArray, ⟨xs.foldl encA pre ++ suf, (xs.foldl encA pre).size⟩) := by
  induction xs generalizing pre acc with
  | nil =>
    simp [decRepeatAux]
  | cons x rest ih =>
    have hrest_app := list_foldl_append encA rest
      (fun p y hy => hAppend p y (List.mem_cons_of_mem x hy)) (encA pre x)
    have hbuf : rest.foldl encA (encA pre x) ++ suf =
        encA pre x ++ (rest.foldl encA ByteArray.empty ++ suf) := by
      rw [hrest_app, byteArray_append_assoc]
    simp only [List.length_cons, List.foldl_cons, decRepeatAux]
    have hx : decA ⟨rest.foldl encA (encA pre x) ++ suf, pre.size⟩ =
        some (x, ⟨rest.foldl encA (encA pre x) ++ suf, (encA pre x).size⟩) := by
      rw [hbuf, hStep pre (rest.foldl encA ByteArray.empty ++ suf) x (List.mem_cons_self ..), ← hbuf]
    simp only [Bind.bind, Option.bind, hx]
    rw [ih
      (fun p s y hy => hStep p s y (List.mem_cons_of_mem x hy))
      (fun p y hy => hAppend p y (List.mem_cons_of_mem x hy))
      (encA pre x) (acc.push x)]
    congr 1
    simp

theorem decArray_encArray
    (encA : ByteArray → α → ByteArray) (decA : Cursor → Option (α × Cursor))
    (pre suf : ByteArray) (xs : Array α) (hsz : xs.size < pow2_32)
    (hStep : ∀ (p s : ByteArray) (x : α), x ∈ xs.toList →
      decA ⟨encA p x ++ s, p.size⟩ = some (x, ⟨encA p x ++ s, (encA p x).size⟩))
    (hAppend : ∀ (p : ByteArray) (x : α), x ∈ xs.toList →
      encA p x = p ++ encA ByteArray.empty x) :
    decArray decA ⟨encArray encA pre xs ++ suf, pre.size⟩ =
      some (xs, ⟨encArray encA pre xs ++ suf, (encArray encA pre xs).size⟩) := by
  unfold encArray decArray
  rw [← Array.foldl_toList]
  have hfold_app := list_foldl_append encA xs.toList hAppend (encU32 pre xs.size)
  have hlen : decU32 ⟨xs.toList.foldl encA (encU32 pre xs.size) ++ suf, pre.size⟩ =
      some (xs.size, ⟨xs.toList.foldl encA (encU32 pre xs.size) ++ suf, (encU32 pre xs.size).size⟩) := by
    rw [hfold_app, byteArray_append_assoc,
      decU32_encU32 pre (xs.toList.foldl encA ByteArray.empty ++ suf) xs.size hsz,
      ← byteArray_append_assoc, ← hfold_app, encU32_size]
  simp only [Bind.bind, Option.bind, hlen]
  have hrep := decRepeatAux_foldl encA decA xs.toList hStep hAppend (encU32 pre xs.size) suf
    (Array.emptyWithCapacity xs.size)
  simpa [Array.length_toList] using hrep

theorem decArrayInt_encArrayInt (pre suf : ByteArray) (xs : Array Int)
    (hsz : xs.size < pow2_32)
    (hpos : ∀ x ∈ xs.toList, (encNatBytesAux ByteArray.empty x.toNat).size < pow2_32)
    (hneg : ∀ x ∈ xs.toList, (encNatBytesAux ByteArray.empty x.natAbs).size < pow2_32) :
    decArrayInt ⟨encArrayInt pre xs ++ suf, pre.size⟩ =
      some (xs, ⟨encArrayInt pre xs ++ suf, (encArrayInt pre xs).size⟩) := by
  unfold encArrayInt decArrayInt
  cases hall : xs.all fitsI64
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hfold_app := list_foldl_append encInt xs.toList
      (fun p y _ => encInt_append p y) (encU32 (pre.push 1) xs.size)
    have htag : decByte ⟨xs.toList.foldl encInt (encU32 (pre.push 1) xs.size) ++ suf, pre.size⟩ =
        some (1, ⟨xs.toList.foldl encInt (encU32 (pre.push 1) xs.size) ++ suf, (pre.push 1).size⟩) := by
      have hbuf : xs.toList.foldl encInt (encU32 (pre.push 1) xs.size) ++ suf =
          pre.push 1 ++ (encU32 ByteArray.empty xs.size ++ (xs.toList.foldl encInt ByteArray.empty ++ suf)) := by
        rw [hfold_app, encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    have hlen : decU32 ⟨xs.toList.foldl encInt (encU32 (pre.push 1) xs.size) ++ suf, (pre.push 1).size⟩ =
        some (xs.size, ⟨xs.toList.foldl encInt (encU32 (pre.push 1) xs.size) ++ suf,
          (encU32 (pre.push 1) xs.size).size⟩) := by
      rw [hfold_app, byteArray_append_assoc,
        decU32_encU32 (pre.push 1) (xs.toList.foldl encInt ByteArray.empty ++ suf) xs.size hsz,
        ← byteArray_append_assoc, ← hfold_app, encU32_size]
    have hne0 : ((1 : UInt8) == 0) = false := rfl
    have heq1 : ((1 : UInt8) == 1) = true := rfl
    simp only [Bind.bind, Option.bind, htag, hne0, Bool.false_eq_true, ↓reduceIte, heq1, hlen]
    have hrep := decRepeatAux_foldl encInt decInt xs.toList
      (fun p s y hy => decInt_encInt p s y (hpos y hy) (hneg y hy))
      (fun p y _ => encInt_append p y)
      (encU32 (pre.push 1) xs.size) suf (Array.emptyWithCapacity xs.size)
    simpa [Array.length_toList] using hrep
  · simp only [↓reduceIte]
    rw [← Array.foldl_toList]
    have hfits : ∀ x ∈ xs.toList, -(pow2_63 : Int) ≤ x ∧ x < (pow2_63 : Int) := by
      intro x hx
      have hmem : ∀ y ∈ xs, fitsI64 y = true := Array.all_eq_true_iff_forall_mem.mp hall
      have hfx : fitsI64 x = true := hmem x (Array.mem_def.mpr hx)
      simpa [fitsI64] using hfx
    have hfold_app := list_foldl_append encI64Raw xs.toList
      (fun p y _ => encI64Raw_append p y) (encU32 (pre.push 0) xs.size)
    have htag : decByte ⟨xs.toList.foldl encI64Raw (encU32 (pre.push 0) xs.size) ++ suf, pre.size⟩ =
        some (0, ⟨xs.toList.foldl encI64Raw (encU32 (pre.push 0) xs.size) ++ suf, (pre.push 0).size⟩) := by
      have hbuf : xs.toList.foldl encI64Raw (encU32 (pre.push 0) xs.size) ++ suf =
          pre.push 0 ++ (encU32 ByteArray.empty xs.size ++ (xs.toList.foldl encI64Raw ByteArray.empty ++ suf)) := by
        rw [hfold_app, encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    have hlen : decU32 ⟨xs.toList.foldl encI64Raw (encU32 (pre.push 0) xs.size) ++ suf, (pre.push 0).size⟩ =
        some (xs.size, ⟨xs.toList.foldl encI64Raw (encU32 (pre.push 0) xs.size) ++ suf,
          (encU32 (pre.push 0) xs.size).size⟩) := by
      rw [hfold_app, byteArray_append_assoc,
        decU32_encU32 (pre.push 0) (xs.toList.foldl encI64Raw ByteArray.empty ++ suf) xs.size hsz,
        ← byteArray_append_assoc, ← hfold_app, encU32_size]
    simp only [Bind.bind, Option.bind, htag, beq_self_eq_true, ↓reduceIte, hlen]
    have hrep := decRepeatAux_foldl encI64Raw decI64Raw xs.toList
      (fun p s y hy => by
        have hf := hfits y hy
        rw [decI64Raw_encI64Raw p s y hf.1 hf.2, encI64Raw_size])
      (fun p y _ => encI64Raw_append p y)
      (encU32 (pre.push 0) xs.size) suf (Array.emptyWithCapacity xs.size)
    simpa [Array.length_toList, Bind.bind, Option.bind] using hrep

private theorem encArrayNat_append (acc : ByteArray) (xs : Array Nat) :
    encArrayNat acc xs = acc ++ encArrayNat ByteArray.empty xs := by
  unfold encArrayNat
  cases xs.all fitsU64
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have h1 := list_foldl_append encNat xs.toList (fun p y _ => encNat_append p y)
    rw [h1 (encU32 (acc.push 1) xs.size), h1 (encU32 (ByteArray.empty.push 1) xs.size)]
    rw [encU32_append (acc.push 1), encU32_append (ByteArray.empty.push 1)]
    rw [byteArray_append_assoc, byteArray_append_assoc, byteArray_push_append]
  · simp only [↓reduceIte]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have h1 := list_foldl_append (fun b n => encU64Raw b (UInt64.ofNat n)) xs.toList
      (fun p y _ => encU64Raw_append p (UInt64.ofNat y))
    rw [h1 (encU32 (acc.push 0) xs.size), h1 (encU32 (ByteArray.empty.push 0) xs.size)]
    rw [encU32_append (acc.push 0), encU32_append (ByteArray.empty.push 0)]
    rw [byteArray_append_assoc, byteArray_append_assoc, byteArray_push_append]

theorem decArrayNat_encArrayNat (pre suf : ByteArray) (xs : Array Nat)
    (hsz : xs.size < pow2_32)
    (hmag : ∀ n ∈ xs.toList, (encNatBytesAux ByteArray.empty n).size < pow2_32) :
    decArrayNat ⟨encArrayNat pre xs ++ suf, pre.size⟩ =
      some (xs, ⟨encArrayNat pre xs ++ suf, (encArrayNat pre xs).size⟩) := by
  unfold encArrayNat decArrayNat
  cases hall : xs.all fitsU64
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hfold_app := list_foldl_append encNat xs.toList
      (fun p y _ => encNat_append p y) (encU32 (pre.push 1) xs.size)
    have htag : decByte ⟨xs.toList.foldl encNat (encU32 (pre.push 1) xs.size) ++ suf, pre.size⟩ =
        some (1, ⟨xs.toList.foldl encNat (encU32 (pre.push 1) xs.size) ++ suf, (pre.push 1).size⟩) := by
      have hbuf : xs.toList.foldl encNat (encU32 (pre.push 1) xs.size) ++ suf =
          pre.push 1 ++ (encU32 ByteArray.empty xs.size ++ (xs.toList.foldl encNat ByteArray.empty ++ suf)) := by
        rw [hfold_app, encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    have hlen : decU32 ⟨xs.toList.foldl encNat (encU32 (pre.push 1) xs.size) ++ suf, (pre.push 1).size⟩ =
        some (xs.size, ⟨xs.toList.foldl encNat (encU32 (pre.push 1) xs.size) ++ suf,
          (encU32 (pre.push 1) xs.size).size⟩) := by
      rw [hfold_app, byteArray_append_assoc,
        decU32_encU32 (pre.push 1) (xs.toList.foldl encNat ByteArray.empty ++ suf) xs.size hsz,
        ← byteArray_append_assoc, ← hfold_app, encU32_size]
    have hne0 : ((1 : UInt8) == 0) = false := rfl
    have heq1 : ((1 : UInt8) == 1) = true := rfl
    simp only [Bind.bind, Option.bind, htag, hne0, Bool.false_eq_true, ↓reduceIte, heq1, hlen]
    have hrep := decRepeatAux_foldl encNat decNat xs.toList
      (fun p s y hy => decNat_encNat p s y (hmag y hy))
      (fun p y _ => encNat_append p y)
      (encU32 (pre.push 1) xs.size) suf (Array.emptyWithCapacity xs.size)
    simpa [Array.length_toList] using hrep
  · simp only [↓reduceIte]
    rw [← Array.foldl_toList]
    have hfits : ∀ n ∈ xs.toList, n < pow2_64 := by
      intro n hn
      have hmem : ∀ y ∈ xs, fitsU64 y = true := Array.all_eq_true_iff_forall_mem.mp hall
      have hfn : fitsU64 n = true := hmem n (Array.mem_def.mpr hn)
      simpa [fitsU64] using hfn
    have hfold_app := list_foldl_append (fun b n => encU64Raw b (UInt64.ofNat n)) xs.toList
      (fun p y _ => encU64Raw_append p (UInt64.ofNat y)) (encU32 (pre.push 0) xs.size)
    have htag : decByte ⟨xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (pre.push 0) xs.size) ++ suf, pre.size⟩ =
        some (0, ⟨xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (pre.push 0) xs.size) ++ suf, (pre.push 0).size⟩) := by
      have hbuf : xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (pre.push 0) xs.size) ++ suf =
          pre.push 0 ++ (encU32 ByteArray.empty xs.size ++
            (xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) ByteArray.empty ++ suf)) := by
        rw [hfold_app, encU32_append, byteArray_append_assoc, byteArray_append_assoc]
      rw [hbuf, decByte_push_append, ← hbuf, byteArray_size_push]
    have hlen : decU32 ⟨xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (pre.push 0) xs.size) ++ suf, (pre.push 0).size⟩ =
        some (xs.size, ⟨xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) (encU32 (pre.push 0) xs.size) ++ suf,
          (encU32 (pre.push 0) xs.size).size⟩) := by
      rw [hfold_app, byteArray_append_assoc,
        decU32_encU32 (pre.push 0)
          (xs.toList.foldl (fun b n => encU64Raw b (UInt64.ofNat n)) ByteArray.empty ++ suf) xs.size hsz,
        ← byteArray_append_assoc, ← hfold_app, encU32_size]
    simp only [Bind.bind, Option.bind, htag, beq_self_eq_true, ↓reduceIte, hlen]
    have hrep := decRepeatAux_foldl
      (fun b n => encU64Raw b (UInt64.ofNat n))
      (fun cur => do let (u, cur') ← decU64Raw cur; some (u.toNat, cur'))
      xs.toList
      (fun p s y hy => by
        simp only [Bind.bind, Option.bind, decU64Raw_encU64Raw, encU64Raw_size]
        have hlt : y < 2 ^ 64 := by
          have := hfits y hy
          simp only [pow2_64] at this
          omega
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt])
      (fun p y _ => encU64Raw_append p (UInt64.ofNat y))
      (encU32 (pre.push 0) xs.size) suf (Array.emptyWithCapacity xs.size)
    simpa [Array.length_toList, Bind.bind, Option.bind] using hrep

theorem decGraph_encGraph (pre suf : ByteArray) (adj : Array (Array Nat))
    (hsz : adj.size < pow2_32)
    (hrow : ∀ row ∈ adj.toList, row.size < pow2_32)
    (hmag : ∀ row ∈ adj.toList, ∀ n ∈ row.toList, (encNatBytesAux ByteArray.empty n).size < pow2_32) :
    decGraph ⟨encGraph pre adj ++ suf, pre.size⟩ =
      some (adj, ⟨encGraph pre adj ++ suf, (encGraph pre adj).size⟩) :=
  decArray_encArray encArrayNat decArrayNat pre suf adj hsz
    (fun p s row hmem => decArrayNat_encArrayNat p s row (hrow row hmem) (hmag row hmem))
    (fun p row _ => encArrayNat_append p row)

theorem decUnit_encUnit (pre suf : ByteArray) (u : Unit) :
    decUnit ⟨encUnit pre u ++ suf, pre.size⟩ =
      some (u, ⟨encUnit pre u ++ suf, (encUnit pre u).size⟩) := by
  cases u
  rfl

theorem decProd_encProd {α β : Type}
    (encA : ByteArray → α → ByteArray) (decA : Cursor → Option (α × Cursor))
    (encB : ByteArray → β → ByteArray) (decB : Cursor → Option (β × Cursor))
    (pre suf : ByteArray) (p : α × β)
    (hAppendB : encB (encA pre p.1) p.2 = encA pre p.1 ++ encB ByteArray.empty p.2)
    (hA : decA ⟨encA pre p.1 ++ (encB ByteArray.empty p.2 ++ suf), pre.size⟩ =
      some (p.1, ⟨encA pre p.1 ++ (encB ByteArray.empty p.2 ++ suf), (encA pre p.1).size⟩))
    (hB : decB ⟨encB (encA pre p.1) p.2 ++ suf, (encA pre p.1).size⟩ =
      some (p.2, ⟨encB (encA pre p.1) p.2 ++ suf, (encB (encA pre p.1) p.2).size⟩)) :
    decProd decA decB ⟨encProd encA encB pre p ++ suf, pre.size⟩ =
      some (p, ⟨encProd encA encB pre p ++ suf, (encProd encA encB pre p).size⟩) := by
  cases p with
  | mk a b =>
    unfold encProd decProd
    dsimp only at hAppendB hA hB ⊢
    have hbuf : encB (encA pre a) b ++ suf = encA pre a ++ (encB ByteArray.empty b ++ suf) := by
      rw [hAppendB, byteArray_append_assoc]
    have hdecA : decA ⟨encB (encA pre a) b ++ suf, pre.size⟩ =
        some (a, ⟨encB (encA pre a) b ++ suf, (encA pre a).size⟩) := by
      rw [hbuf, hA]
    simp only [Bind.bind, Option.bind, hdecA, hB]

/-! ## Response Envelope Soundness Lemmas -/

private theorem respTag_push_append (b : UInt8) (suf : ByteArray) :
    respTag (ByteArray.empty.push b ++ suf) = some b := by
  unfold respTag
  have hlt : 0 < (ByteArray.empty.push b ++ suf).size := by
    rw [byteArray_size_append, byteArray_size_push, byteArray_size_empty]
    omega
  simp only [hlt, ↓reduceDIte]
  congr 1

theorem respTag_encOk (payload : ByteArray) :
    respTag (encOk payload) = some 0 :=
  respTag_push_append 0 payload

theorem respTag_encErr (code : UInt8) :
    respTag (encErr code) = some code := by
  have h : encErr code = ByteArray.empty.push code ++ ByteArray.empty :=
    (byteArray_append_empty _).symm
  rw [h]
  exact respTag_push_append code ByteArray.empty

theorem respTag_encProtocolError (msg : String) :
    respTag (encProtocolError msg) = some 255 := by
  unfold encProtocolError encString
  dsimp only
  rw [encU32_append, byteArray_append_assoc]
  exact respTag_push_append 255 (encU32 ByteArray.empty msg.toUTF8.size ++ msg.toUTF8)

end FFI.Codec
