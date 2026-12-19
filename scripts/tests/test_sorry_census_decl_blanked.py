"""Declaration headers are scanned in blanked text, not raw text.

DECL_RE ran over the raw source, so a `]` inside an attribute string
ended the attribute prefix early (`@[deprecated "use bar] instead"]`
lost its theorem) and a comment between the keyword and a wrapped
name (`theorem -- note` then the name on the next line) broke the
keyword/name join. Both holes were attributed to the previous
declaration, which also breaks baseline matching keyed by
(file, decl). Scanning the comment/literal-blanked text (offsets
preserved, quoted names live) sees the same headers the lexer does.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def decls(source):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["decl"] for row in sorry_census.census(root)]


class DeclBlanked(unittest.TestCase):
    def test_attribute_string_with_closing_bracket_owns_its_hole(self):
        source = (
            "theorem before : True := trivial\n"
            '@[deprecated "use bar] instead"] theorem bar : True := sorry\n'
        )
        self.assertEqual(decls(source), ["theorem bar"])

    def test_comment_between_keyword_and_name_owns_its_hole(self):
        source = (
            "theorem before : True := trivial\n"
            "theorem -- the main result\n"
            "  after : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem after"])

    def test_comment_line_between_keyword_and_name_owns_its_hole(self):
        source = (
            "theorem before : True := trivial\n"
            "theorem\n"
            "  -- a note\n"
            "  after : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem after"])

    def test_attribute_string_with_bracket_pair_unchanged(self):
        source = (
            "theorem before : True := trivial\n"
            '@[deprecated "see [1]"] theorem bar : True := sorry\n'
        )
        self.assertEqual(decls(source), ["theorem bar"])

    def test_nested_bracket_attribute_unchanged(self):
        source = (
            "theorem before : True := trivial\n"
            "@[simp [foo]] theorem bar : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem bar"])

    def test_declaration_in_comment_still_invisible(self):
        source = (
            "-- theorem ghost : True := trivial\n"
            "theorem real : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem real"])

    def test_plain_unchanged(self):
        source = "theorem one : True := sorry\ntheorem two : True := sorry\n"
        self.assertEqual(decls(source), ["theorem one", "theorem two"])


if __name__ == "__main__":
    unittest.main()
