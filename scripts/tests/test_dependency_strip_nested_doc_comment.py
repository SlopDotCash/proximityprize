"""A nested `/--/` must close its nested comment in strip_lean_comments.

Lean lexes `/--` as a doc token only where a comment starts; inside a
block comment, `finishCommentBlock` advances a nested `/-` past the `-`
only, so the `-/` in a nested `/--/` closes the nested comment (the
shared lexer in scripts/lean_lexer.py scans it the same way). The
fallback stripper skipped the doc marker for nested openers too, so
`/- /--/ -/` never closed the outer comment and every following import
was hidden -- shrinking the dependency graph on the budget-exhausted
fallback path.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class StripNestedDocCommentTest(unittest.TestCase):
    def test_nested_doc_slash_closes_nested_comment(self):
        text = "/- /--/ -/\nimport ArkLib.Real\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertIn("import ArkLib.Real", stripped)

    def test_top_level_doc_slash_still_does_not_close(self):
        text = "/--/ still doc -/\nimport ArkLib.Real\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("still doc", stripped)
        self.assertIn("import ArkLib.Real", stripped)

    def test_nested_doc_with_body_keeps_outer_comment(self):
        text = "/- outer /-- doc -/ still outer -/\nimport ArkLib.Real\n"
        stripped = gdg.strip_lean_comments(text)
        self.assertNotIn("still outer", stripped)
        self.assertIn("import ArkLib.Real", stripped)


if __name__ == "__main__":
    unittest.main()
