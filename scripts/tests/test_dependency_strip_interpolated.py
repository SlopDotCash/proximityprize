"""An interpolated hole's nested string must not open a phantom string.

The fallback comment stripper skipped a string literal by scanning to
the next unescaped quote, so in `s!"{f "x"}"` it ended the literal at
the hole's opening quote and the hole's closing quote then opened a
phantom string that swallowed the following comment marker -- the
import-looking text inside that comment survived as live code. Holes
are code: nested literals and comments inside them lex as code, the
same reading the shared lean_lexer gives the primary path.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class StripInterpolatedTest(unittest.TestCase):
    def test_nested_string_in_hole_does_not_swallow_comment(self):
        text = ('def s := s!"{f "x"}"\n'
                '-- import ArkLib.Hidden\n'
                'import ArkLib.Real\n')
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_dbg_trace_hole_does_not_swallow_comment(self):
        text = ('def s : IO Unit := do dbg_trace "{f "x"}"\n'
                '-- import ArkLib.Hidden\n'
                'import ArkLib.Real\n')
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_comment_inside_hole_is_stripped(self):
        text = ('def s := s!"{f "x" /- import ArkLib.Hidden -/}"\n'
                'import ArkLib.Real\n')
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("ArkLib.Hidden", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_plain_string_with_braces_still_skipped(self):
        text = 'def s := "{x}" -- gone\nimport ArkLib.Real\n'
        stripped = gdg.strip_lean_comments(text)
        self.assertIn('"{x}"', stripped)
        self.assertNotIn("gone", stripped)
        self.assertIn("import ArkLib.Real", stripped)


if __name__ == "__main__":
    unittest.main()
