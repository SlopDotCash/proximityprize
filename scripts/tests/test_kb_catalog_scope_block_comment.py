"""A trailing block comment must not hide a scope command.

Lean allows `namespace Foo /- note -/` (spaced or glued, closed on the
line or running past it). The scope patterns allowed only a trailing
`--` comment, so such a namespace/section/end/mutual was not tracked
at all and declarations inside it were catalogued under the wrong
namespace -- the block-comment sibling of the glued `--` case.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class ScopeBlockCommentTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_namespace_section_end_mutual_block_comments(self):
        decls = self.parse(
            "namespace Foo /- note -/\n"
            "theorem bar : True := trivial\n"
            "section S /- inner -/\n"
            "theorem baz : True := trivial\n"
            "end S /- done -/\n"
            "mutual /- block -/\n"
            "theorem qux : True := trivial\n"
            "end /- mutual done -/\n"
            "end Foo /- all done -/\n"
            "theorem top : True := trivial\n")
        by_name = {d["name"]: d for d in decls}
        self.assertEqual(by_name["Foo.bar"]["namespace"], "Foo")
        self.assertEqual(by_name["Foo.baz"]["namespace"], "Foo")
        self.assertEqual(by_name["Foo.qux"]["namespace"], "Foo")
        self.assertEqual(by_name["top"]["namespace"], "")


    def test_nested_comments_and_trailing_whitespace(self):
        decls = self.parse(
            "namespace Foo /- /- deep -/ x -/ -- note\n"
            "theorem one : True := trivial\n"
            "end Foo   \n"
            "theorem two : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.one", "two"])

    def test_namespace_block_comment(self):
        decls = self.parse(
            "namespace Foo /- note -/\n"
            "theorem bar : True := trivial\n"
            "end Foo/-done-/\n"
            "theorem baz : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.bar", "baz"])

    def test_section_and_mutual_block_comment(self):
        decls = self.parse(
            "namespace Foo\n"
            "section Bar /- note -/\n"
            "theorem bar : True := trivial\n"
            "end Bar\n"
            "mutual /- note -/\n"
            "theorem baz : True := trivial\n"
            "end\n"
            "theorem qux : True := trivial\n"
            "end Foo\n")
        self.assertEqual([d["name"] for d in decls],
                         ["Foo.bar", "Foo.baz", "Foo.qux"])

    def test_unclosed_block_comment_still_opens_scope(self):
        decls = self.parse(
            "namespace Foo /- note\n"
            "still comment -/\n"
            "theorem bar : True := trivial\n"
            "end Foo\n")
        self.assertEqual([d["name"] for d in decls], ["Foo.bar"])


if __name__ == "__main__":
    unittest.main()
