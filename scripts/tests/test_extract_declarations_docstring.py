"""A declaration sharing its line with a docstring close must be catalogued."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


def decls(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Fixture.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["short_name"], d["kind"], d["doc"]) for d in parse_file(path)]


class DocstringSameLine(unittest.TestCase):
    def test_one_line_docstring_then_declaration(self):
        self.assertEqual(
            decls("/-- doc -/ def foo := 1\ndef bar := 2\n"),
            [("foo", "def", "doc"), ("bar", "def", "")],
        )

    def test_multiline_docstring_closing_on_declaration_line(self):
        self.assertEqual(
            decls("/-- doc\nmore -/ def foo := 1\ndef bar := 2\n"),
            [("foo", "def", "doc more"), ("bar", "def", "")],
        )

    def test_attribute_after_docstring_close(self):
        self.assertEqual(
            decls("/-- doc -/ @[simp] def foo := 1\n"),
            [("foo", "def", "doc")],
        )

    def test_nested_block_comment_inside_docstring(self):
        # Lean block comments nest: the first -/ closes only the inner
        # comment, so the declaration after the real close is catalogued.
        self.assertEqual(
            decls("/-- a /- b -/ c -/ def foo := 1\ndef bar := 2\n"),
            [("foo", "def", "a /- b -/ c"), ("bar", "def", "")],
        )
        self.assertEqual(
            decls("/-- a /- b\n-/ c -/ def foo := 1\ndef bar := 2\n"),
            [("foo", "def", "a /- b -/ c"), ("bar", "def", "")],
        )

    def test_docstring_body_starting_with_slash_keeps_its_text(self):
        # /--/ does not close the docstring: the body starts after /--,
        # so the / is body text and the docstring ends at the real -/.
        # The old scan closed it at the marker dash plus that slash and
        # catalogued the declaration with doc "/".
        self.assertEqual(
            decls("/--/foo -/ def foo := 1\n"),
            [("foo", "def", "/foo")],
        )
        self.assertEqual(
            decls("/--/foo\nbar -/ def foo := 1\n"),
            [("foo", "def", "/foo bar")],
        )

    def test_nested_opener_consumes_just_the_block_delimiter(self):
        # Lean.Parser.finishCommentBlock consumes /- at nested depth,
        # so the next -/ in /--/ closes that inner block.
        self.assertEqual(
            decls("/-- a /--/ b -/ def foo := 1\n"),
            [("foo", "def", "a /--/ b")],
        )
        self.assertEqual(
            decls("/-- a\n /--/ b -/ def foo := 1\n"),
            [("foo", "def", "a /--/ b")],
        )

    def test_docstring_on_own_line_still_attaches(self):
        self.assertEqual(
            decls("/-- doc -/\ndef foo := 1\n"),
            [("foo", "def", "doc")],
        )


if __name__ == "__main__":
    unittest.main()
