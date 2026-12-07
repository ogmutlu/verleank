"""Adversarial unit tests for `verleank.scanner` (Lean 4.36.0 escape & axiom scanner)."""

from __future__ import annotations

import pytest

from verleank.scanner import (
    parse_print_axioms,
    scan_banned_constructs,
    strip_lean_comments_and_strings,
)


def _rules(src: str, *, allow_partial: bool = False) -> set[str]:
    return {
        v.rule
        for v in scan_banned_constructs(
            src, "Test.lean", allow_partial=allow_partial
        )
    }


def test_clean_lean_with_comments_strings_and_char_literals_passes() -> None:
    src = r'''
/-!
Doc comment mentioning sorry, admit, axiom, unsafe, native_decide,
@[implemented_by foo], attribute [extern "bar"], macro, elab, partial def.
/- nested comment with sorry and "unterminated quote -/
-/
-- line comment: sorry admit axiom opaque @[csimp]

def ok (x : Int) (xs : Array Int) (h : 0 < xs.size) : String :=
  let c1 : Char := '"'
  let c2 : Char := '\''
  let x' := xs[0]'h
  let msg := "sorry axiom @[implemented_by evil] attribute [extern \"x\"]"
  let raw := r#"raw "string" with sorry and @[csimp]"#
  let interp := s!"plain sorry text {x + x'}"
  let _ := (c1, c2, msg, raw, interp)
  "done"
'''
    assert _rules(src) == set()


@pytest.mark.parametrize(
    ("snippet", "expected_rule"),
    [
        ("theorem t : True := by sorry", "sorry"),
        ("theorem t : True := by admit", "admit"),
        ("axiom cheat : False", "custom_axiom"),
        ("noncomputable axiom cheat : False", "custom_axiom"),
        ("local axiom cheat : False", "custom_axiom"),
        ("def a := 1; axiom cheat : False", "custom_axiom"),
        ("private opaque hidden : Int", "opaque_def"),
        ("noncomputable opaque hidden : Int", "opaque_def"),
        ("theorem t : 1 + 1 = 2 := by native_decide", "native_decide"),
        ("unsafe def bad : Int := 0", "unsafe"),
        ("@[implemented_by fastImpl] def slow (n : Nat) : Nat := n", "implemented_by"),
        ("@[inline,\n  implemented_by fastImpl]\ndef slow (n : Nat) : Nat := n", "implemented_by"),
        ("attribute [implemented_by fastImpl] slow", "implemented_by"),
        ("local attribute [inline, implemented_by fastImpl] slow", "implemented_by"),
        ('@[extern "c_cheat"] def f (n : Nat) : Nat := n', "extern_attr"),
        ('attribute [extern "c_cheat"] f', "extern_attr"),
        ("@[csimp] theorem fake : a = b := rfl", "csimp_attr"),
        ("attribute [csimp] fake", "csimp_attr"),
        ("set_option debug.skipKernelTC true", "debug_option"),
        ("def bad := Lean.ofReduceBool true", "ofReduceBool"),
        ("def bad := Lean.trustCompiler", "trustCompiler"),
        ("macro \"cheat\" : tactic => `(tactic| trivial)", "metaprogramming"),
        ("elab \"cheat\" : command => pure ()", "metaprogramming"),
        ("syntax \"cheat\" : term", "metaprogramming"),
        ("initialize foo : IO.Ref Nat ← IO.mkRef 0", "metaprogramming"),
        ("run_cmd pure ()", "metaprogramming"),
        ("noncomputable partial def loop (n : Nat) : Nat := loop n", "partial_def"),
    ],
)
def test_scanner_catches_direct_and_attribute_escapes(snippet: str, expected_rule: str) -> None:
    assert expected_rule in _rules(snippet)


def test_scanner_char_quote_cannot_blind_subsequent_escapes() -> None:
    """Char literal `'"'` must NOT start a string literal and hide later escapes."""
    src = """
def decoy : Char := '"'
attribute [implemented_by evil] target
theorem t : True := by sorry
"""
    rules = _rules(src)
    assert "implemented_by" in rules
    assert "sorry" in rules


def test_scanner_raw_string_with_inner_quotes_cannot_desync() -> None:
    src = '''
def s : String := r#"contains " single quote"#
theorem t : True := by native_decide
'''
    assert _rules(src) == {"native_decide"}


def test_scanner_interpolated_string_scans_embedded_code() -> None:
    """Executable code inside `s!"...{expr}..."` MUST be scanned, including nested interpolations."""
    src = '''
def sneak1 : String := s!"value = {by native_decide}"
def sneak2 : String := s!"outer {s!"inner {sorry}"}"
'''
    rules = _rules(src)
    assert "native_decide" in rules
    assert "sorry" in rules


def test_scanner_escaped_backslash_before_closing_quote() -> None:
    src = r'''
def s : String := "trailing backslash\\"
theorem t : True := by sorry
'''
    assert _rules(src) == {"sorry"}


def test_scanner_primed_proof_argument_is_not_treated_as_char_literal() -> None:
    """`xs[i]'(by sorry)` uses Lean's proof-term apostrophe, not a char literal."""
    src = """
def f (xs : Array Int) (i : Nat) : Int :=
  xs[i]'(by sorry)
"""
    assert "sorry" in _rules(src)


def test_scanner_preserves_line_numbers_across_multiline_comments_and_strings() -> None:
    src = """/-
line 2
line 3
-/
def s := "line 5
line 6"
theorem bad : True := by sorry
"""
    cleaned = strip_lean_comments_and_strings(src)
    assert cleaned.count("\n") == src.count("\n")
    viols = scan_banned_constructs(src, "LineCheck.lean")
    assert len(viols) == 1
    assert viols[0].line == 7
    assert viols[0].rule == "sorry"


def test_parse_print_axioms_reports_standard_and_forbidden() -> None:
    out = """
'good_thm' depends on axioms: [propext, Classical.choice, Quot.sound]
'pure_thm' does not depend on any axioms
'bad_thm' depends on axioms: [propext, sorryAx, bad_thm._native.native_decide.ax_1]
"""
    reports = parse_print_axioms(out)
    assert len(reports) == 3
    assert reports[0].declaration == "good_thm" and reports[0].ok
    assert reports[1].declaration == "pure_thm" and reports[1].ok and reports[1].axioms == ()
    assert reports[2].declaration == "bad_thm" and not reports[2].ok
    assert set(reports[2].non_standard) == {"sorryAx", "bad_thm._native.native_decide.ax_1"}
