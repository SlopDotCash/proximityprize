#!/usr/bin/env python3
"""Scope commands with a trailing block comment still move the stack.

`namespace Foo--note` (glued line comment) was tracked, but
`namespace Foo /- note -/` matched no scope regex, so every
declaration inside was catalogued under the empty namespace; the
same applied to `section`, `end` and `mutual` with a trailing
block comment.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_declarations


def parse(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "F.lean"
        path.write_text(text, encoding="utf-8")
        return extract_declarations.parse_file(path)


class ScopeBlockCommentTests(unittest.TestCase):
    def test_namespace_section_end_mutual_block_comments(self):
        decls = parse(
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


if __name__ == "__main__":
    unittest.main()
