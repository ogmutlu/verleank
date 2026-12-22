import GeneratedTypes
import GeneratedSpec

/-!
A YAML double-quoted string writer that never changes the text.

Same algorithm and same output as the Rust version in `projects/yaml_verified`. It follows PyYAML's
`Emitter.write_double_quoted`, with one change: a line is never broken between the backslash that protects
a leading space and that space.
-/

namespace Impl

open GeneratedTypes

/-- Whether `ch` can be written as it is. -/
def isPlain (ch : Int) (allowUnicode : Bool) : Bool :=
  if ch < 0x7F then
    0x20 ≤ ch && ch != 0x22 && ch != 0x5C
  else
    allowUnicode &&
      ((0xA0 ≤ ch && ch ≤ 0xD7FF && ch != 0x2028 && ch != 0x2029) ||
        (0xE000 ≤ ch && ch ≤ 0xFFFD && ch != 0xFEFF))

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

/-- Append the escape sequence for `ch`. -/
def pushEscape (out : Array Int) (ch : Int) : Array Int :=
  let out := out.push 0x5C
  match escapeLetter ch with
  | some letter => out.push letter
  | none =>
    if ch ≤ 0xFF then pushHex (out.push 0x78) ch.toNat 2 -- \xNN
    else if ch ≤ 0xFFFF then pushHex (out.push 0x75) ch.toNat 4 -- \uNNNN
    else pushHex (out.push 0x55) ch.toNat 8 -- \UNNNNNNNN

def pushSpaces (out : Array Int) : (count : Nat) → Array Int
  | 0 => out
  | count + 1 => pushSpaces (out.push 0x20) count

/-- End the line with a backslash and indent the next one. If a space comes next, protect it with another
backslash; otherwise the reader would take it for indentation. -/
def pushLineBreak (out : Array Int) (indent : Nat) (beforeSpace : Bool) : Array Int :=
  let out := pushSpaces ((out.push 0x5C).push 0x0A) indent
  if beforeSpace then out.push 0x5C else out

/-- Write `text[i:]`. `isProtected` means that the line has just been broken and the backslash that protects
`text[i]`, a space, is already written. -/
def writeFrom (text : Array Int) (indent width : Nat) (allowUnicode : Bool)
    (i : Nat) (out : Array Int) (col : Nat) (afterEscape isProtected : Bool) : Array Int :=
  if h : i < text.size then
    let ch := text[i]
    let inner := 0 < i && i + 1 < text.size
    if isPlain ch allowUnicode then
      -- `!isProtected` is the fix: PyYAML may break the line here and write a second backslash.
      if inner && !isProtected && (ch == 0x20 || afterEscape) && width < col then
        let out := pushLineBreak out indent (ch == 0x20)
        let col := if ch == 0x20 then indent + 1 else indent
        writeFrom text indent width allowUnicode (i + 1) (out.push ch) (col + 1) false false
      else
        writeFrom text indent width allowUnicode (i + 1) (out.push ch) (col + 1) false false
    else
      let before := out.size
      let out := pushEscape out ch
      let col := col + (out.size - before)
      -- `width + 1`: PyYAML does not count the last character of an escape.
      if inner && width + 1 < col then
        let beforeSpace := text.getD (i + 1) 0 == 0x20
        let out := pushLineBreak out indent beforeSpace
        let col := if beforeSpace then indent + 1 else indent
        writeFrom text indent width allowUnicode (i + 1) out col true beforeSpace
      else
        writeFrom text indent width allowUnicode (i + 1) out col true false
  else
    out
termination_by text.size - i

def write_quoted (text : Array (Int)) (column : Int) (indent : Int) (width : Int) (allow_unicode : Bool) : Array (Int) :=
  let out := (Array.mkEmpty (text.size + 2)).push 0x22
  (writeFrom text indent.toNat width.toNat allow_unicode 0 out (column.toNat + 1) false false).push 0x22

end Impl
