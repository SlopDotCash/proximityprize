"""Tests for declarations after a same-line block comment."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as ed


def parse(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Foo.lean"
        path.write_text(text, encoding="utf-8")
        return ed.parse_file(path)


class BlockCommentPrefixTests(unittest.TestCase):
    def test_declaration_after_block_comment_is_catalogued(self):
        decls = parse("/- note -/ def foo := 1\n")
        self.assertEqual([d["name"] for d in decls], ["foo"])

    def test_namespace_after_block_comment_applies(self):
        decls = parse(
            "/- note -/ namespace Bar\ndef baz := 2\nend Bar\ndef qux := 3\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("Bar.baz", "Bar"), ("qux", "")],
        )

    def test_declaration_after_multiline_comment_close(self):
        decls = parse("/- multi\nline -/ def foo := 1\n")
        self.assertEqual([d["name"] for d in decls], ["foo"])

    def test_docstring_after_block_comment_still_pairs(self):
        decls = parse("/- note -/ /-- The foo. -/ def foo := 1\n")
        self.assertEqual([d["name"] for d in decls], ["foo"])
        self.assertIn("The foo.", decls[0]["doc"])

    def test_comment_only_lines_still_contribute_nothing(self):
        decls = parse("/- def fake := 0 -/\n-- def alsoFake := 0\ndef real := 1\n")
        self.assertEqual([d["name"] for d in decls], ["real"])


if __name__ == "__main__":
    unittest.main()
