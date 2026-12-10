"""find_sorries_in_diff must only report a `sorry` that is live Lean code.

The old code decided "is this in a comment" by looking for `--` on the added
line and skipping the `sorry` when it came after one. That is wrong in both
directions:

- a `sorry` inside a string literal (`def s : String := "sorry"`) or a block
  comment (`/- ... sorry ... -/`) has no `--` before it, so the tracker filed
  a bogus "proof obligation" issue for a theorem that proves nothing;
- a real `sorry` on the same line as a string containing `--`
  (`have h : String := "--"; sorry`) was skipped, so a genuine proof
  obligation never got its issue.

The fix lexes the full file with the repo's own `lean_lexer` and only counts
a `sorry` that is live code at its attributed line: comments, docstrings and
string/char/raw-string text are blanked, while an interpolation hole stays
live code, so `s!"val: {sorry}"` is still reported.
"""
import importlib.util
import sys
import tempfile
import types
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]

# google.generativeai is only used when sorry-tracker calls the Gemini API;
# stub it so the module imports without the package installed.
if "google.generativeai" not in sys.modules:
    _genai = types.ModuleType("google.generativeai")
    _genai.GenerativeModel = object
    _google = types.ModuleType("google")
    _google.generativeai = _genai
    sys.modules["google"] = _google
    sys.modules["google.generativeai"] = _genai

spec = importlib.util.spec_from_file_location("sorry_tracker", SCRIPTS / "sorry-tracker.py")
sorry_tracker = importlib.util.module_from_spec(spec)
sys.modules["sorry_tracker"] = sorry_tracker
spec.loader.exec_module(sorry_tracker)


class FindSorriesInDiffNonCode(unittest.TestCase):
    def run_diff(self, file_text: str, diff_text: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(file_text, encoding="utf-8")
            diff_path = root / "change.diff"
            diff_path.write_text(diff_text, encoding="utf-8")
            return sorry_tracker.find_sorries_in_diff(
                str(diff_path), str(root), False)

    @staticmethod
    def header(path: str = "ArkLib/Foo.lean") -> str:
        return (f"diff --git a/{path} b/{path}\n"
                f"--- a/{path}\n"
                f"+++ b/{path}\n")

    def test_sorry_in_string_literal_is_ignored(self) -> None:
        file_text = 'def stringMention : String := "sorry"\n'
        diff = self.header() + (
            "@@ -0,0 +1,1 @@\n"
            '+def stringMention : String := "sorry"\n'
        )
        self.assertEqual(self.run_diff(file_text, diff), [])

    def test_sorry_in_block_comment_is_ignored(self) -> None:
        file_text = "/- A block comment that mentions sorry. -/\ndef ok : Nat := 1\n"
        diff = self.header() + (
            "@@ -0,0 +1,2 @@\n"
            "+/- A block comment that mentions sorry. -/\n"
            "+def ok : Nat := 1\n"
        )
        self.assertEqual(self.run_diff(file_text, diff), [])

    def test_sorry_in_multiline_block_comment_is_ignored(self) -> None:
        file_text = (
            "/- A block comment\n"
            "   mentioning sorry on its middle line. -/\n"
            "def ok : Nat := 1\n"
        )
        diff = self.header() + (
            "@@ -0,0 +1,3 @@\n"
            "+/- A block comment\n"
            "+   mentioning sorry on its middle line. -/\n"
            "+def ok : Nat := 1\n"
        )
        self.assertEqual(self.run_diff(file_text, diff), [])

    def test_sorry_in_docstring_is_ignored(self) -> None:
        file_text = (
            "/-- A docstring that mentions sorry but proves nothing. -/\n"
            "def docMention : Nat := 42\n"
        )
        diff = self.header() + (
            "@@ -0,0 +1,2 @@\n"
            "+/-- A docstring that mentions sorry but proves nothing. -/\n"
            "+def docMention : Nat := 42\n"
        )
        self.assertEqual(self.run_diff(file_text, diff), [])

    def test_sorry_after_dashdash_string_is_reported(self) -> None:
        file_text = (
            "theorem stringDashSorry : True := by\n"
            '  have h : String := "--"; sorry\n'
        )
        diff = self.header() + (
            "@@ -0,0 +1,2 @@\n"
            "+theorem stringDashSorry : True := by\n"
            '+  have h : String := "--"; sorry\n'
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 2)
        self.assertEqual(found[0]["decl_name"], "stringDashSorry")

    def test_real_sorry_is_still_reported(self) -> None:
        file_text = "theorem realSorry : True := by\n  sorry\n"
        diff = self.header() + (
            "@@ -0,0 +1,2 @@\n"
            "+theorem realSorry : True := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 2)
        self.assertEqual(found[0]["decl_name"], "realSorry")

    def test_sorry_in_interpolation_hole_is_reported(self) -> None:
        file_text = 'def f : String := s!"val: {sorry}"\n'
        diff = self.header() + (
            "@@ -0,0 +1,1 @@\n"
            '+def f : String := s!"val: {sorry}"\n'
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 1)

    def test_real_sorry_after_identical_comment_line_is_reported(self) -> None:
        # Review follow-up: attribution by first exact-content match picked
        # the identical `sorry` line inside the block comment, the live-code
        # check then dropped the genuine added sorry. The hunk header says
        # which occurrence was added.
        file_text = (
            "/-\n"
            "  sorry\n"
            "-/\n"
            "theorem realOne : True := by\n"
            "  sorry\n"
        )
        diff = self.header() + (
            "@@ -1,3 +1,5 @@\n"
            " /-\n"
            "   sorry\n"
            " -/\n"
            "+theorem realOne : True := by\n"
            "+  sorry\n"
        )
        found = self.run_diff(file_text, diff)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0]["line_num"], 5)
        self.assertEqual(found[0]["decl_name"], "realOne")


if __name__ == "__main__":
    unittest.main()
