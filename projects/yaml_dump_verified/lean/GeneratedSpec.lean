import SpecCore
import GeneratedTypes

/-!
Specification of a small YAML dumper: loading what it writes gives back the same data.

The data is what JSON has, without decimals: None, booleans, whole numbers, text, lists and dictionaries.
Text is a list of Unicode code points (`[ord(c) for c in s]`).

`read_document` defines how a YAML loader reads a document that is written on one line. It works in two steps:

1. `split` cuts the text into pieces: `{"a": [1, 2]}` becomes `{` `"a"` `:` `[` `1` `,` `2` `]` `}`.
2. `add_part` builds the data: a closing bracket turns everything from its opening bracket on into one value.

It is stricter than real loaders and rejects whatever the dumper does not need. So whatever it accepts, PyYAML
reads the same way (tested in `pbt/test_domain_pbt.py`).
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

/-- Read one more character of a string. -/
def read_char (reader : Reader) (ch : Int) : Reader := Id.run do
  match reader with
  | (Reader.Inside (text)) =>
    return (read_inside (text) (ch))
  | (Reader.AfterBackslash (text)) =>
    return (read_escape (text) (ch))
  | (Reader.HexCode (text) (code) (missing)) =>
    return (read_hex (text) (code) (missing) (ch))
  | (Reader.Finished (_)) =>
    return Reader.Invalid
  | Reader.Invalid =>
    return Reader.Invalid

/-- A minus sign, a digit or a small letter. -/
def is_word_char (ch : Int) : Bool :=
  ((((ch) == ((45 : Int))) || ((decide (((48 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((57 : Int)))))) || ((decide (((97 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((122 : Int))))))

def new_piece (ch : Int) : Piece := Id.run do
  if ((ch) == ((34 : Int))) then
    return (Piece.Quoted ((Reader.Inside (#[]))))
  if (is_word_char (ch)) then
    return (Piece.Word (#[ch]))
  return (Piece.Mark (ch))

def is_finished (reader : Reader) : Bool := Id.run do
  match reader with
  | (Reader.Finished (_)) =>
    return true
  | _ =>
    return false

/-- `ch` continues the last piece or starts a new one. Spaces after a comma or colon are skipped. -/
def add_char (pieces : Array (Piece)) (ch : Int) : Array (Piece) := Id.run do
  let mut before := ((pieces).extract (Int.toNat ((0 : Int))) (Int.toNat ((((pieces).size : Int) - (1 : Int)))))
  let mut last := ((if ((((pieces).size : Int) - (1 : Int))) < 0 then none else (pieces)[Int.toNat ((((pieces).size : Int) - (1 : Int)))]?).getD ((Piece.Mark ((0 : Int)))))
  match last with
  | (Piece.Quoted (reader)) =>
    if (!((is_finished (reader)))) then
      return ((before) ++ (#[(Piece.Quoted ((read_char (reader) (ch))))]))
  | (Piece.Word (word)) =>
    if (is_word_char (ch)) then
      return ((before) ++ (#[(Piece.Word (((word) ++ (#[ch]))))]))
  | (Piece.Mark (mark)) =>
    if (((ch) == ((32 : Int))) && (((mark) == ((44 : Int))) || ((mark) == ((58 : Int))))) then
      return pieces
  return ((pieces) ++ (#[(new_piece (ch))]))

def split (yaml : Array (Int)) : Array (Piece) := Id.run do
  let mut pieces := (#[] : Array (Piece))
  for ch in yaml do
    pieces := (add_char (pieces) (ch))
  return pieces

/-- A whole number without extra zeros in front (YAML reads `010` as 8). -/
def read_digits (digits : Array (Int)) : Option (Int) := Id.run do
  if (((((digits).size : Int)) == ((0 : Int))) || (!(((digits).attach.toList.all (fun ⟨ch, _⟩ => ((decide (((48 : Int)) ≤ (ch))) && (decide ((ch) ≤ ((57 : Int)))))))))) then
    return none
  if ((decide ((((digits).size : Int)) > ((1 : Int)))) && ((((if ((0 : Int)) < 0 then none else (digits)[Int.toNat ((0 : Int))]?).getD ((0 : Int)))) == ((48 : Int)))) then
    return none
  let mut value := (0 : Int)
  for ch in digits do
    value := ((value * (10 : Int)) + (ch - (48 : Int)))
  return (some (value))

def read_word (word : Array (Int)) : Option (Value) := Id.run do
  if ((word) == (#[(110 : Int), (117 : Int), (108 : Int), (108 : Int)])) then
    return (some (Value.Null))
  if ((word) == (#[(116 : Int), (114 : Int), (117 : Int), (101 : Int)])) then
    return (some ((Value.Flag (true))))
  if ((word) == (#[(102 : Int), (97 : Int), (108 : Int), (115 : Int), (101 : Int)])) then
    return (some ((Value.Flag (false))))
  let mut negative := ((((if ((0 : Int)) < 0 then none else (word)[Int.toNat ((0 : Int))]?).getD ((0 : Int)))) == ((45 : Int)))
  let mut number := (read_digits ((if negative then ((word).extract (Int.toNat ((1 : Int))) (Int.toNat (((word).size : Int)))) else word)))
  match number with
  | none =>
    return none
  | (some (__opt_number_0)) =>
    return (some ((Value.Number ((if negative then (-(__opt_number_0)) else __opt_number_0)))))

/-- Words and strings are data. `Sign(0)` stands for a mistake, which no later step accepts. -/
def read_piece (piece : Piece) : Part := Id.run do
  match piece with
  | (Piece.Mark (ch)) =>
    return (Part.Sign (ch))
  | (Piece.Word (word)) =>
    let mut value := (read_word (word))
    match value with
    | none =>
      return (Part.Sign ((0 : Int)))
    | (some (__opt_value_0)) =>
      return (Part.Data (__opt_value_0))
  | (Piece.Quoted (reader)) =>
    match reader with
    | (Reader.Finished (text)) =>
      return (Part.Data ((Value.Text (text))))
    | _ =>
      return (Part.Sign ((0 : Int)))

/-- `a, b, c`: a value and a comma take turns. -/
def make_list (parts : Array (Part)) : Option (Value) := Id.run do
  let mut items := (#[] : Array (Value))
  let mut turn := (0 : Int)
  let mut ok := true
  for part in parts do
    match part with
    | (Part.Data (value)) =>
      items := ((items) ++ (#[value]))
      ok := (ok && ((turn) == ((0 : Int))))
    | (Part.Sign (ch)) =>
      ok := ((ok && ((turn) == ((1 : Int)))) && ((ch) == ((44 : Int))))
    turn := ((1 : Int) - turn)
  return (if (ok && (((turn) == ((1 : Int))) || ((((parts).size : Int)) == ((0 : Int))))) then (some ((Value.Items (items)))) else none)

def is_text (value : Value) : Bool := Id.run do
  match value with
  | (Value.Text (_)) =>
    return true
  | _ =>
    return false

def text_of (value : Value) : Array (Int) := Id.run do
  match value with
  | (Value.Text (text)) =>
    return text
  | _ =>
    return #[]

/-- `"k": a, "m": b`: a key, a colon, a value and a comma take turns. -/
def make_dict (parts : Array (Part)) : Option (Value) := Id.run do
  let mut keys := (#[] : Array (Array (Int)))
  let mut values := (#[] : Array (Value))
  let mut turn := (0 : Int)
  let mut ok := true
  for part in parts do
    match part with
    | (Part.Data (value)) =>
      if ((turn) == ((0 : Int))) then
        keys := ((keys) ++ (#[(text_of (value))]))
        ok := (ok && (is_text (value)))
      else
        values := ((values) ++ (#[value]))
        ok := (ok && ((turn) == ((2 : Int))))
    | (Part.Sign (ch)) =>
      ok := (ok && ((((turn) == ((1 : Int))) && ((ch) == ((58 : Int)))) || (((turn) == ((3 : Int))) && ((ch) == ((44 : Int))))))
    turn := (if ((turn) == ((3 : Int))) then (0 : Int) else (turn + (1 : Int)))
  return (if (ok && (((turn) == ((3 : Int))) || ((((parts).size : Int)) == ((0 : Int))))) then (some ((Value.Entries (keys) (values)))) else none)

/-- Where the last opening bracket is, or -1. -/
def last_open (parts : Array (Part)) : Int := Id.run do
  let mut found := (-((1 : Int)))
  for _i_nat in [0:Int.toNat (((parts).size : Int))] do
    let i : Int := (_i_nat : Int)
    let mut part := ((if (i) < 0 then none else (parts)[Int.toNat (i)]?).getD ((Part.Sign ((0 : Int)))))
    if (((part) == ((Part.Sign ((91 : Int))))) || ((part) == ((Part.Sign ((123 : Int)))))) then
      found := i
  return found

/-- A closing bracket turns everything from its opening bracket on into one piece of data. -/
def add_part (parts : Array (Part)) (part : Part) : Array (Part) := Id.run do
  let mut start := (last_open (parts))
  let mut opening := ((if (start) < 0 then none else (parts)[Int.toNat (start)]?).getD ((Part.Sign ((0 : Int)))))
  let mut inner := ((parts).extract (Int.toNat ((start + (1 : Int)))) (Int.toNat (((parts).size : Int))))
  let mut value := (none : Option (Value))
  if (((opening) == ((Part.Sign ((91 : Int))))) && ((part) == ((Part.Sign ((93 : Int)))))) then
    value := (make_list (inner))
  if (((opening) == ((Part.Sign ((123 : Int))))) && ((part) == ((Part.Sign ((125 : Int)))))) then
    value := (make_dict (inner))
  match value with
  | none =>
    return ((parts) ++ (#[part]))
  | (some (__opt_value_0)) =>
    return ((((parts).extract (Int.toNat ((0 : Int))) (Int.toNat (start)))) ++ (#[(Part.Data (__opt_value_0))]))

/-- The data a YAML loader gets from `yaml`, or None if this reader does not accept it. -/
def read_document (yaml : Array (Int)) : Option (Value) := Id.run do
  let mut parts := (#[] : Array (Part))
  for piece in (split (yaml)) do
    parts := (add_part (parts) ((read_piece (piece))))
  match ((if ((0 : Int)) < 0 then none else (parts)[Int.toNat ((0 : Int))]?).getD ((Part.Sign ((0 : Int))))) with
  | (Part.Data (value)) =>
    return (if ((((parts).size : Int)) == ((1 : Int))) then (some (value)) else none)
  | (Part.Sign (_)) =>
    return none

/-- Every number is a Unicode code point. -/
def is_text_list (text : Array (Int)) : Bool :=
  ((text).attach.toList.all (fun ⟨c, _⟩ => ((decide (((0 : Int)) ≤ (c))) && (decide ((c) ≤ ((1114111 : Int)))))))

/--
Text is real text, and every key has a value and at most 100 characters.

PyYAML refuses to load a key that takes more than 1024 characters in the file, and one character can take 10.
-/
def loadable (value : Value) : Bool := Id.run do
  match value with
  | (Value.Text (text)) =>
    return (is_text_list (text))
  | (Value.Items (items)) =>
    return ((items).attach.toList.all (fun ⟨item, _⟩ => (loadable (item))))
  | (Value.Entries (keys) (values)) =>
    let mut keys_ok := ((keys).attach.toList.all (fun ⟨key, _⟩ => ((is_text_list (key)) && (decide ((((key).size : Int)) ≤ ((100 : Int)))))))
    return ((((((keys).size : Int)) == (((values).size : Int))) && keys_ok) && ((values).attach.toList.all (fun ⟨item, _⟩ => (loadable (item)))))
  | _ =>
    return true

def dump_pre (value : Value) : Prop :=
  (((loadable (value))) = (true))

/-- Write `value` as one line of YAML, such as `{"name": "Ada", "tags": ["x", "y"]}`. -/
def dump_post (value : Value) (res : Array (Int)) : Prop :=
  (((read_document (res))) = (value))

end GeneratedSpec
