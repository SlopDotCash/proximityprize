"""A bare `end` closing a `mutual` block must not pop the namespace.

Lean's `mutual` command opens a block closed by a bare `end`, just like a
`section`. The catalog parser treated that `end` as closing whatever scope
was on top of its stack, so it popped the enclosing namespace instead:
every declaration after the first `mutual` block in a namespaced file lost
its namespace. Real case: `ArkLib/ToMathlib/GGR11EraseDecodeTree.lean` —
92 of its 105 declarations were catalogued bare (`redDepth`,
`leafCount_leaf`, ...) instead of under
`InterleavedCode.GGR11.EraseDecodeTree`.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


class MutualBlockScopeTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return parse_file(path)

    def test_end_closing_mutual_does_not_pop_namespace(self):
        decls = self.parse(
            "namespace Foo.Bar\n"
            "namespace Baz\n"
            "mutual\n"
            "def a : Nat := 0\n"
            "def b : Nat := 1\n"
            "end\n"
            "\n"
            "def c : Nat := 2\n"
            "end Baz\n"
            "theorem t : True := trivial\n"
            "end Foo.Bar\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [
                ("a", "Foo.Bar.Baz"),
                ("b", "Foo.Bar.Baz"),
                ("c", "Foo.Bar.Baz"),
                ("t", "Foo.Bar"),
            ],
        )

    def test_sequential_mutual_blocks_keep_namespace(self):
        decls = self.parse(
            "namespace N\n"
            "mutual\n"
            "def a : Nat := 0\n"
            "end\n"
            "mutual\n"
            "def b : Nat := 1\n"
            "end\n"
            "def c : Nat := 2\n"
            "end N\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("a", "N"), ("b", "N"), ("c", "N")],
        )

    def test_mutual_with_trailing_comment_and_at_top_level(self):
        decls = self.parse(
            "mutual -- mutually recursive helpers\n"
            "def a : Nat := 0\n"
            "end\n"
            "namespace N\n"
            "mutual\n"
            "def b : Nat := 1\n"
            "end\n"
            "def c : Nat := 2\n"
            "end N\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("a", ""), ("b", "N"), ("c", "N")],
        )


if __name__ == "__main__":
    unittest.main()
