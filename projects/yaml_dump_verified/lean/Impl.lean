import GeneratedTypes
import GeneratedSpec

/-!
A small YAML dumper that writes everything on one line, such as `{"name": "Ada", "tags": ["x", "y"]}`.

Every function appends to `out`. Text is always in double quotes, and everything except plain ASCII is
escaped, as PyYAML does by default.
-/

namespace Impl

open GeneratedTypes

/-- Whether `ch` can be written as it is. -/
def isPlain (ch : Int) : Bool :=
  0x20 ≤ ch && ch ≤ 0x7E && ch != 0x22 && ch != 0x5C

/-- The letter that stands for `ch` after a backslash, if there is one. -/
def escapeLetter (ch : Int) : Option Int :=
  match ch with
  | 0x00 => some 0x30 -- \0
  | 0x07 => some 0x61 -- \a
  | 0x08 => some 0x62 -- \b
  | 0x09 => some 0x74 -- \t
  | 0x0A => some 0x6E -- \n
  | 0x0B => some 0x76 -- \v
  | 0x0C => some 0x66 -- \f
  | 0x0D => some 0x72 -- \r
  | 0x1B => some 0x65 -- \e
  | 0x22 => some 0x22 -- \"
  | 0x5C => some 0x5C -- \\
  | 0x85 => some 0x4E -- \N
  | 0xA0 => some 0x5F -- \_
  | 0x2028 => some 0x4C -- \L
  | 0x2029 => some 0x50 -- \P
  | _ => none

/-- Append the lowest `digits` hexadecimal digits of `code`, in upper case. -/
def pushHex (out : Array Int) (code : Nat) : (digits : Nat) → Array Int
  | 0 => out
  | left + 1 =>
    let digit := (code >>> (4 * left)) % 16
    pushHex (out.push (if digit < 10 then 0x30 + digit else 0x37 + digit)) code left

/-- Append one character of a text. -/
def pushChar (out : Array Int) (ch : Int) : Array Int :=
  if isPlain ch then out.push ch
  else
    let out := out.push 0x5C
    match escapeLetter ch with
    | some letter => out.push letter
    | none =>
      if ch ≤ 0xFF then pushHex (out.push 0x78) ch.toNat 2 -- \xNN
      else if ch ≤ 0xFFFF then pushHex (out.push 0x75) ch.toNat 4 -- \uNNNN
      else pushHex (out.push 0x55) ch.toNat 8 -- \UNNNNNNNN

/-- Append a text in double quotes. -/
def pushText (out text : Array Int) : Array Int :=
  (text.foldl pushChar (out.push 0x22)).push 0x22

/-- Append a number in decimal digits. -/
def pushNat (out : Array Int) (n : Nat) : Array Int :=
  if n < 10 then out.push (0x30 + n)
  else (pushNat out (n / 10)).push (0x30 + (n % 10 : Nat))

def pushInt (out : Array Int) : Int → Array Int
  | .ofNat n => pushNat out n
  | .negSucc n => pushNat (out.push 0x2D) (n + 1)

/-- Append `, `, except before the first element. -/
def pushComma (out : Array Int) (first : Bool) : Array Int :=
  if first then out else (out.push 0x2C).push 0x20

mutual

def pushValue (out : Array Int) : Value → Array Int
  | .Null => out ++ #[0x6E, 0x75, 0x6C, 0x6C]
  | .Flag true => out ++ #[0x74, 0x72, 0x75, 0x65]
  | .Flag false => out ++ #[0x66, 0x61, 0x6C, 0x73, 0x65]
  | .Number n => pushInt out n
  | .Text text => pushText out text
  | .Items ⟨items⟩ => (pushItems (out.push 0x5B) items true).push 0x5D
  | .Entries keys ⟨values⟩ => (pushEntries (out.push 0x7B) keys.toList values true).push 0x7D

/-- `a, b, c` -/
def pushItems (out : Array Int) : (items : List Value) → (first : Bool) → Array Int
  | [], _ => out
  | item :: items, first => pushItems (pushValue (pushComma out first) item) items false

/-- `"k": a, "m": b` -/
def pushEntries (out : Array Int) : (keys : List (Array Int)) → (values : List Value) → (first : Bool) → Array Int
  | key :: keys, value :: values, first =>
    let out := ((pushText (pushComma out first) key).push 0x3A).push 0x20
    pushEntries (pushValue out value) keys values false
  | _, _, _ => out

end

def dump (value : Value) : Array (Int) := pushValue #[] value

end Impl
