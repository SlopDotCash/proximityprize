"""A char literal holding a quote must not open a string in strip_lean_comments.

The fallback comment stripper skipped string literals but not char
literals, so the '"' in '\'"\'' started a phantom string that swallowed
everything up to the next quote -- including a following comment marker,
whose import-looking text then survived as live code (or a real import
after it was hidden inside the phantom string).
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class StripCharLiteralTest(unittest.TestCase):
    def test_quote_char_literal_does_not_swallow_comment(self):
        text = "def q : Char := '\"'\n-- import ArkLib.Hidden\nimport ArkLib.Real\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_comment_marker_char_literals_are_kept(self):
        text = "def a : Char := '-'\ndef b : Char := '/'\n-- gone\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertIn("'-'", stripped)
        self.assertIn("'/'", stripped)
        self.assertNotIn("gone", stripped)

    def test_quote_char_literal_after_a_number_does_not_swallow_comment(self):
        text = "def q := 1'\"'\n-- import ArkLib.Hidden\nimport ArkLib.Real\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_raw_string_after_a_number_does_not_swallow_comment(self):
        text = 'def s := 1r"\\" \n-- import ArkLib.Hidden\nimport ArkLib.Real\n'
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_primed_identifier_ending_in_a_digit_is_not_a_char_literal(self):
        text = 'def foo1\' := "x" -- gone\n'
        stripped = gdg.strip_lean_comments(text)
        self.assertIn("foo1'", stripped)
        self.assertNotIn("gone", stripped)

    def test_primed_identifier_is_not_a_char_literal(self):
        text = "def foo' := 1 -- gone\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertIn("foo'", stripped)
        self.assertNotIn("gone", stripped)


if __name__ == "__main__":
    unittest.main()
