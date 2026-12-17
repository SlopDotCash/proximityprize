"""A trailing comment may be glued to a scope command's name.

Lean's lexer starts a ``--`` comment even with no space before it, so
``namespace Foo--note`` opens ``Foo``. The scope patterns required
whitespace before the comment, so such a namespace (or section/end)
was not tracked at all and declarations inside it were catalogued
under the wrong namespace.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class ScopeGluedCommentTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_namespace_glued_comment(self):
        decls = self.parse(
            "namespace Foo--note\n"
            "theorem bar : True := trivial\n"
            "end Foo\n"
            "theorem baz : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.bar", "baz"])

    def test_end_glued_comment(self):
        decls = self.parse(
            "namespace Foo\n"
            "theorem bar : True := trivial\n"
            "end Foo--done\n"
            "theorem baz : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.bar", "baz"])

    def test_section_glued_comment(self):
        decls = self.parse(
            "namespace Foo\n"
            "section Bar--note\n"
            "theorem bar : True := trivial\n"
            "end Bar\n"
            "theorem baz : True := trivial\n"
            "end Foo\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.bar", "Foo.baz"])


if __name__ == "__main__":
    unittest.main()
