import SpecCore
import GeneratedTypes

/-!
Specification of a YAML double-quoted string writer that never changes the text.

The contract: whatever `write_quoted` writes, a YAML loader reads back as the same text.

PyYAML's own writer (`Emitter.write_double_quoted`) breaks this promise: when the indentation is at least
as wide as the line, it can write two backslashes in a row, which means a real backslash.

Text is a list of Unicode code points (`[ord(c) for c in s]`). `read_quoted` defines how a loader reads a
double-quoted string. It is stricter than real loaders: it rejects anything that `write_quoted` does not
need, such as a line break without a backslash. So whatever it accepts, PyYAML's loader reads the same way
(tested in `pbt/test_domain_pbt.py`).
-/

set_option autoImplicit false

namespace GeneratedSpec

open SpecCore GeneratedTypes

/-- Characters that may appear unescaped (no control characters, line breaks or byte order mark). -/
def is_printable (ch : Int) : Bool := Id.run do
  if ((((ch) == ((8232 : Int))) || ((ch) == ((8233 : Int)))) || ((ch) == ((65279 : Int)))) then
    return false
  return ((((decide (((32 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((126 : Int))))) || ((decide (((160 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((55295 : Int)))))) || ((decide (((57344 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((65533 : Int))))))

/-- The character that a backslash followed by `ch` stands for, such as a tab for `\t`. -/
def named_escape (ch : Int) : Option (Int) := Id.run do
  match ch with
  | 48 =>
    return (some ((0 : Int)))
  | 97 =>
    return (some ((7 : Int)))
  | 98 =>
    return (some ((8 : Int)))
  | 116 =>
    return (some ((9 : Int)))
  | 110 =>
    return (some ((10 : Int)))
  | 118 =>
    return (some ((11 : Int)))
  | 102 =>
    return (some ((12 : Int)))
  | 114 =>
    return (some ((13 : Int)))
  | 101 =>
    return (some ((27 : Int)))
  | 32 =>
    return (some ((32 : Int)))
  | 34 =>
    return (some ((34 : Int)))
  | 92 =>
    return (some ((92 : Int)))
  | 78 =>
    return (some ((133 : Int)))
  | 95 =>
    return (some ((160 : Int)))
  | 76 =>
    return (some ((8232 : Int)))
  | 80 =>
    return (some ((8233 : Int)))
  | _ =>
    return none

/-- The value of a hexadecimal digit. -/
def hex_value (ch : Int) : Option (Int) := Id.run do
  if ((decide (((48 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((57 : Int))))) then
    return (some ((ch - (48 : Int))))
  if ((decide (((65 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((70 : Int))))) then
    return (some (((ch - (65 : Int)) + (10 : Int))))
  if ((decide (((97 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((102 : Int))))) then
    return (some (((ch - (97 : Int)) + (10 : Int))))
  return none

/-- Read `ch` between two characters of the string. -/
def read_inside (text : Array (Int)) (ch : Int) : Reader := Id.run do
  if ((ch) == ((34 : Int))) then
    return (Reader.Finished (text))
  if ((ch) == ((92 : Int))) then
    return (Reader.AfterBackslash (text))
  if (is_printable (ch)) then
    return (Reader.Inside (((text) ++ (#[ch]))))
  return Reader.Invalid

/-- Read `ch` just after a backslash. -/
def read_escape (text : Array (Int)) (ch : Int) : Reader := Id.run do
  if ((ch) == ((10 : Int))) then
    return (Reader.NextLine (text) (false))
  if ((ch) == ((120 : Int))) then
    return (Reader.HexCode (text) ((0 : Int)) ((2 : Int)))
  if ((ch) == ((117 : Int))) then
    return (Reader.HexCode (text) ((0 : Int)) ((4 : Int)))
  if ((ch) == ((85 : Int))) then
    return (Reader.HexCode (text) ((0 : Int)) ((8 : Int)))
  let mut meaning := (named_escape (ch))
  match meaning with
  | none =>
    return Reader.Invalid
  | (some (__opt_meaning_0)) =>
    return (Reader.Inside (((text) ++ (#[__opt_meaning_0]))))

/-- Read `ch` as the next digit of a character code. -/
def read_hex (text : Array (Int)) (code : Int) (missing : Int) (ch : Int) : Reader := Id.run do
  let mut digit := (hex_value (ch))
  match digit with
  | none =>
    return Reader.Invalid
  | (some (__opt_digit_0)) =>
    let mut value := ((code * (16 : Int)) + __opt_digit_0)
    if (decide ((missing) > ((1 : Int)))) then
      return (Reader.HexCode (text) (value) ((missing - (1 : Int))))
    if (decide ((value) > ((1114111 : Int)))) then
      return Reader.Invalid
    return (Reader.Inside (((text) ++ (#[value]))))

/-- Read one more character. -/
def read_char (reader : Reader) (ch : Int) : Reader := Id.run do
  match reader with
  | Reader.BeforeQuote =>
    if ((ch) == ((34 : Int))) then
      return (Reader.Inside (#[]))
    return Reader.Invalid
  | (Reader.Inside (text)) =>
    return (read_inside (text) (ch))
  | (Reader.AfterBackslash (text)) =>
    return (read_escape (text) (ch))
  | (Reader.HexCode (text) (code) (missing)) =>
    return (read_hex (text) (code) (missing) (ch))
  | (Reader.NextLine (text) (indented)) =>
    if ((ch) == ((32 : Int))) then
      return (Reader.NextLine (text) (true))
    if indented then
      return (read_inside (text) (ch))
    return Reader.Invalid
  | (Reader.Finished (_)) =>
    return Reader.Invalid
  | Reader.Invalid =>
    return Reader.Invalid

/-- The text a YAML loader gets from a complete double-quoted string, or None if it is not one. -/
def read_quoted (yaml : Array (Int)) : Option (Array (Int)) := Id.run do
  let mut reader := (Reader.BeforeQuote : Reader)
  for ch in yaml do
    reader := (read_char (reader) (ch))
  match reader with
  | (Reader.Finished (text)) =>
    return (some (text))
  | _ =>
    return none

/-- The written string has fewer than 2^32 characters, even if every character starts a new line. -/
def fits (text : Array (Int)) (column : Int) (indent : Int) : Bool :=
  (decide ((((column + (2 : Int)) + (((text).size : Int) * (indent + (13 : Int))))) < ((4294967296 : Int))))

def write_quoted_pre (text : Array (Int)) (column : Int) (indent : Int) (width : Int) (_allow_unicode : Bool) : Prop :=
  (((∀ c, ((((c) ∈ (text))) → ((((((0 : Int)) ≤ (c))) ∧ (((c) ≤ ((1114111 : Int))))))))) ∧ (((((column) ≥ ((0 : Int)))) ∧ (((indent) ≥ ((1 : Int)))))) ∧ ((((((0 : Int)) ≤ (width))) ∧ (((width) < ((4294967296 : Int)))))) ∧ ((((fits (text) (column) (indent))) = (true))))

/--
Write `text` as a YAML double-quoted string.

The opening quote goes at `column`. Lines longer than `width` are broken where possible, and each new
line starts with `indent` spaces. Non-ASCII characters are escaped unless `allow_unicode` is true.
-/
def write_quoted_post (text : Array (Int)) (_column : Int) (_indent : Int) (_width : Int) (_allow_unicode : Bool) (res : Array (Int)) : Prop :=
  (((read_quoted (res))) = (text))

end GeneratedSpec
