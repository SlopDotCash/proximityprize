#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Focused tests for source-trust-audit's distinct blind-spot mutations."""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("source-trust-audit.py")
SPEC = importlib.util.spec_from_file_location("source_trust_audit", SCRIPT)
assert SPEC and SPEC.loader
AUDIT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = AUDIT
SPEC.loader.exec_module(AUDIT)


class SourceTrustAuditTests(unittest.TestCase):
    def test_production_and_acceptance_sources_are_inventoried(self) -> None:
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory:
            try:
                os.chdir(directory)
                subprocess.run(["git", "init", "-q"], check=True)
                for path in ["ArkLib/Production.lean", "ArkLib/Tests/Acceptance.lean",
                             "ArkLib/Research/ProximityGap/Research.lean",
                             "ArkLib/Extensions/Retained.lean",
                             "scripts/DeliberatelyInvalid.lean"]:
                    source = Path(path)
                    source.parent.mkdir(parents=True, exist_ok=True)
                    source.write_text("example : True := by sorry\n", encoding="utf-8")
                subprocess.run(["git", "add", "."], check=True)
                tree = subprocess.check_output(["git", "write-tree"], text=True).strip()
                expected = {"ArkLib/Production.lean", "ArkLib/Tests/Acceptance.lean",
                            "ArkLib/Research/ProximityGap/Research.lean",
                            "ArkLib/Extensions/Retained.lean"}
                for ref in [None, tree]:
                    self.assertEqual({path for path, _ in AUDIT.tracked_sources(ref)}, expected)
                    self.assertEqual(AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 4)
            finally:
                os.chdir(previous)

    def test_non_ascii_tracked_paths_are_inventoried(self) -> None:
        # With git's default core.quotePath, `ls-files`/`ls-tree` print a
        # non-ASCII path C-quoted ("ArkLib/\316\261.lean"), which does not end
        # in .lean; the file must still be inventoried, not silently skipped.
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory:
            try:
                os.chdir(directory)
                subprocess.run(["git", "init", "-q"], check=True)
                subprocess.run(["git", "config", "core.quotePath", "true"], check=True)
                for path in ["ArkLib/Plain.lean", "ArkLib/α.lean"]:
                    source = Path(path)
                    source.parent.mkdir(parents=True, exist_ok=True)
                    source.write_text("example : True := by sorry\n", encoding="utf-8")
                subprocess.run(["git", "add", "."], check=True)
                tree = subprocess.check_output(["git", "write-tree"], text=True).strip()
                expected = {"ArkLib/Plain.lean", "ArkLib/α.lean"}
                for ref in [None, tree]:
                    self.assertEqual({path for path, _ in AUDIT.tracked_sources(ref)}, expected)
                    self.assertEqual(AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 2)
            finally:
                os.chdir(previous)

    def tokens(self, source: str) -> list[tuple[str, str]]:
        return [(item.kind, item.token) for item in AUDIT.scan_source("Fixture.lean", source)]

    def test_source_only_admissions_are_visible(self) -> None:
        source = """
example : True := by sorry
structure Defaults where
  value : Nat := by sorry
def withAutoparam (n : Nat := by admit) := n
"""
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("example", "example")), 1)
        self.assertEqual(tokens.count(("admission", "sorry")), 2)
        self.assertEqual(tokens.count(("admission", "admit")), 1)

    def test_comments_strings_and_quoted_identifiers_do_not_create_noise(self) -> None:
        source = '''
-- sorry native_decide example axiom
/- outer sorry /- nested admit -/ Lean.trustCompiler -/
def message := "sorry native_decide"
def rawMessage := r##"quoted " sorry native_decide example axiom"##
def «sorry» := 1
def quoted := `sorry
def quotedNative := `native_decide
'''
        self.assertEqual(self.tokens(source), [])

    def test_quoted_identifier_components_still_name_the_axiom(self) -> None:
        # Quoting turns a keyword into a name (`«sorry»` above), but it does
        # not change an identifier: `«sorryAx»` is the `sorryAx` axiom and
        # `«Lean».ofReduceBool` is `Lean.ofReduceBool`, so the inventory
        # must see them (scripts/sorry_census.py counts `«sorryAx»` as a
        # hole for the same reason). Qualified user names and name literals
        # with quoted components stay silent.
        source = """
def bare : Nat := «sorryAx»
def rooted : Nat := _root_.«sorryAx»
def quotedRoot : Nat := «_root_».sorryAx
def bothQuoted : Nat := «_root_».«sorryAx»
def spliced : Nat := s!"{«sorryAx»}"
#check «Lean».ofReduceBool
#check Lean.«trustCompiler»
def qualified := Foo.«sorryAx»
def quotedQualifier := «Foo».sorryAx
def literal := `«sorryAx»
def nativeLiteral := `«Lean».ofReduceBool
"""
        tokens = self.tokens(source)
        self.assertEqual(
            [token for kind, token in tokens if kind == "admission"],
            ["«sorryAx»", "_root_.«sorryAx»", "«_root_».sorryAx",
             "«_root_».«sorryAx»", "«sorryAx»"])
        self.assertEqual(
            [token for kind, token in tokens if kind == "native_trust"],
            ["«Lean».ofReduceBool", "Lean.«trustCompiler»"])

    def test_interpolated_splices_are_code_not_literal_text(self) -> None:
        # A `sorry` spliced into a string is a live term, not prose: `s!"{sorry}"`
        # and `throwError "{sorry}"` both elaborate the spliced `sorry`.
        source = """
def fromBang : Nat := s!"{sorry}"
def fromThrow : True := by throwError "{admit}"
def fromNative : String := s!"{native_decide}"
"""
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)
        self.assertEqual(tokens.count(("admission", "admit")), 1)
        self.assertEqual(
            [token for kind, token in tokens if kind == "native_trust"],
            ["native_decide"],
        )

    def test_plain_string_splice_is_a_conservative_false_positive(self) -> None:
        # A bare string may be read as interpolated by Lean built-ins such as
        # `throwError`, so the audit fails closed here, mirroring
        # scripts/sorry_census.py. A string with no splice stays silent.
        self.assertEqual(
            self.tokens('def m := "{sorry}"\n'), [("admission", "sorry")]
        )
        self.assertEqual(self.tokens('def m := "sorry"\n'), [])

    def test_unmatched_brace_in_plain_string_does_not_swallow_code(self) -> None:
        # A plain string holding an unmatched "{" is not an interpolation:
        # reading it as a splice left the closing quote to open a phantom
        # string that masked every admission after it.
        source = 'def brace : String := "{"\nexample : True := by sorry\n'
        self.assertEqual(
            self.tokens(source),
            [("example", "example"), ("admission", "sorry")],
        )
        source = 'def s := "{a} {"\nexample : True := by sorry\n'
        self.assertEqual(
            self.tokens(source),
            [("example", "example"), ("admission", "sorry")],
        )

    def test_nested_strings_and_braces_inside_a_splice(self) -> None:
        # A `}` inside a nested string must not close the splice early, and a
        # token inside a nested string literal stays literal text.
        self.assertEqual(
            self.tokens('def m : String := s!"{sorry ++ "}"}"\n').count(
                ("admission", "sorry")
            ),
            1,
        )
        self.assertEqual(self.tokens('def m : String := s!"{f "sorry"}"\n'), [])

    def test_raw_strings_never_interpolate(self) -> None:
        self.assertEqual(self.tokens('def m := r"{sorry}"\n'), [])
        self.assertEqual(self.tokens('def m := r#"{sorry}"#\n'), [])

    def test_identifier_ending_in_r_does_not_open_a_raw_string(self) -> None:
        # `foor"a\"b"` is the identifier `foor` followed by a plain string.
        # Reading its `r` as a raw-string opener closed the literal at the
        # escaped quote, and the trailing quote opened a phantom string
        # that swallowed the `sorry` after it.
        source = 'def x := foor"a\\"b" ++ sorry\n'
        self.assertEqual(self.tokens(source), [("admission", "sorry")])
        # A genuine raw string after a number token still never interpolates.
        self.assertEqual(self.tokens('def x := 1r"{sorry}"\n'), [])
        self.assertEqual(self.tokens('def x := 1e5r#"{sorry}"#\n'), [])

    def test_quote_character_literal_does_not_open_a_phantom_string(self) -> None:
        # `'"'` is a character literal; the `"` inside it must not start a
        # string that swallows the code after it.
        source = "def c := '\"'\nexample : True := by sorry\n"
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)

    def test_identifier_prime_does_not_open_a_phantom_char_literal(self) -> None:
        # Reviewer case (nalaa-tralalaa, PR #879): in `f' '"'`, the first
        # `'` is the prime suffix of identifier `f'`, not a char literal
        # opener. Matching `' '` as a char literal left the `"` to open a
        # phantom string that swallowed the `sorry` below.
        source = "def x := f' '\"'\nexample : True := by sorry\n"
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)
        self.assertEqual(tokens.count(("example", "example")), 1)

    def test_primed_identifier_before_real_char_literal(self) -> None:
        # A primed identifier before a genuine char literal, and an
        # escaped-quote char literal: neither may hide the `sorry`.
        source = "def y := g' 'a'\ndef q := '\\''\nexample : True := by sorry\n"
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)
        self.assertEqual(tokens.count(("example", "example")), 1)

    def test_char_literal_holding_a_quote_does_not_swallow_later_code(self) -> None:
        source = """
def quote : Char := '"'
example : True := by sorry
axiom hidden : True
"""
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)
        self.assertEqual(tokens.count(("explicit_axiom", "axiom")), 1)

    def test_prime_suffixed_name_before_a_char_literal(self) -> None:
        source = """
def f (x' : Char) : Char := 'a'
example : True := by sorry
"""
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)

    def test_unicode_and_bang_primed_names_do_not_open_char_literals(self) -> None:
        # `α'` and `get!'` are primed names (Lean `isIdRest`), so the
        # `'` after them must not pair with a later `'` into a char literal.
        # A quoted part is different: Lean's `identFnAux` continues a
        # `«...»` component only at a dot (scripts/lean_lexer.py's COMP
        # is likewise a complete component), so in `«x»'"'` the quote
        # opens the char literal `'"'` and the sorry after it counts.
        for name in ["α'", "get!'"]:
            with self.subTest(name=name):
                source = f"def x := {name} '\"'\nexample : True := by sorry\n"
                tokens = self.tokens(source)
                self.assertEqual(tokens.count(("admission", "sorry")), 1)
        source = "def x := «x»'\"'\nexample : True := by sorry\n"
        tokens = self.tokens(source)
        self.assertEqual(tokens.count(("admission", "sorry")), 1)

    def test_char_literal_after_a_number_does_not_open_a_phantom_string(self) -> None:
        # A numeric token ends before `'`, so `1'"'` is the number `1` and
        # the character literal `'"'` (checked with a custom `syntax` in
        # scripts/tests/test_lean_lexer.py). Treating the `'` as a prime
        # suffix left the `"` to open a phantom string that swallowed the
        # `sorry` below. An identifier ending in a digit (`x1'"'`) is
        # still a primed name followed by a plain string.
        for number in ["1", "1e5", "0x1", "0xAF", "9" * 100]:
            with self.subTest(number=number):
                source = f"fooChar {number}'\"'\nexample : True := by sorry\n"
                tokens = self.tokens(source)
                self.assertEqual(tokens.count(("admission", "sorry")), 1)
        source = "def x := x1'\"sorry\"\n"
        self.assertEqual(self.tokens(source), [])

    def test_prefix_bang_does_not_hide_an_admission(self) -> None:
        self.assertEqual(
            self.tokens("def x : Bool := !sorry\n"),
            [("admission", "sorry")],
        )

    def test_bang_and_question_names_are_not_admissions(self) -> None:
        # `!` and `?` continue a Lean identifier (`isIdRest`), so
        # `sorry!`, `example?`, `axiom!` and `native_decide!` are ordinary
        # declaration names, and `x!sorry` is one name — none of them is
        # the keyword or tactic it starts with. The bare forms still count.
        source = (
            "def sorry! : Nat := 1\n"
            "def example? : Nat := 2\n"
            "def axiom! : Nat := 3\n"
            "def native_decide! : Nat := 4\n"
            "def x := x!sorry\n"
            "def y := !x!sorry\n"
        )
        self.assertEqual(self.tokens(source), [])
        source = "example : True := by sorry\n"
        self.assertEqual(
            self.tokens(source),
            [("example", "example"), ("admission", "sorry")])

    def test_doc_comment_opener_does_not_close_itself(self) -> None:
        # Lean lexes `/--` (and `/-!`) as a doc-comment token and only then
        # scans the body, so the `-/` overlapping the opener in `/--/` does
        # not close it: the `sorry` is doc prose, not an admission.
        source = "/--/ sorry -/\ntheorem ok : True := trivial\n"
        self.assertEqual(self.tokens(source), [])
        # An empty doc comment still ends at its real closing `-/`, and a
        # `sorry` after it stays visible.
        source = "/---/\nexample : True := by sorry\n"
        self.assertEqual(self.tokens(source), [("example", "example"),
                                                ("admission", "sorry")])

    def test_nonallowlistable_native_trust_spellings_are_visible(self) -> None:
        source = """
example : True := by native_decide
#check Lean.ofReduceBool
#check Lean.trustCompiler
"""
        native = [token for kind, token in self.tokens(source) if kind == "native_trust"]
        self.assertEqual(native, ["native_decide", "Lean.ofReduceBool", "Lean.trustCompiler"])

    def test_diff_is_stable_across_line_moves_and_counts_duplicates(self) -> None:
        old = AUDIT.scan_source("Fixture.lean", "example : True := by sorry\n")
        moved = AUDIT.scan_source("Fixture.lean", "\n\nexample : True := by sorry\n")
        doubled = AUDIT.scan_source(
            "Fixture.lean", "example : True := by sorry\nexample : True := by sorry\n"
        )
        self.assertEqual(AUDIT.multiset_difference(moved, old), [])
        added = AUDIT.multiset_difference(doubled, old)
        self.assertEqual([(item.kind, item.token) for item in added], [
            ("example", "example"),
            ("admission", "sorry"),
        ])


if __name__ == "__main__":
    unittest.main()
