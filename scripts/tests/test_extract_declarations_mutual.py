"""`mutual` blocks must not corrupt namespace tracking in the KB catalog.

`scripts/kb/extract_declarations.py` tracks `namespace`/`section`/`end` on a
stack to attach fully-qualified names. A bare `mutual` block is closed by a
bare `end`, but `mutual` was not tracked, so that `end` popped the enclosing
namespace instead. Every declaration after the first `mutual ... end` in
`ArkLib/ToMathlib/GGR11EraseDecodeTree.lean` was then recorded with a wrong
(empty or truncated) namespace — 98 of its 105 declarations.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
KB_DIR = SCRIPTS_DIR / "kb"
sys.path.insert(0, str(KB_DIR))

import extract_declarations as ed


def parse_source(text: str) -> list[dict]:
    """Parse `text` as one Lean file and return its declaration records."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Sample.lean"
        path.write_text(text, encoding="utf-8")
        return ed.parse_file(path)


class MutualNamespaceTests(unittest.TestCase):
    def test_decls_after_mutual_end_keep_namespace(self):
        decls = parse_source(
            "namespace Foo.Bar\n"
            "\n"
            "mutual\n"
            "  def a : Nat := 0\n"
            "  def b : Nat := a\n"
            "end\n"
            "\n"
            "def c : Nat := a + b\n"
            "\n"
            "theorem c_eq : c = 0 := rfl\n"
            "\n"
            "end Foo.Bar\n"
        )
        by_line = {d["line"]: d for d in decls}
        self.assertEqual(by_line[4]["name"], "Foo.Bar.a")
        self.assertEqual(by_line[5]["name"], "Foo.Bar.b")
        self.assertEqual(by_line[8]["name"], "Foo.Bar.c")
        self.assertEqual(by_line[10]["name"], "Foo.Bar.c_eq")

    def test_labelled_end_after_mutual_closes_namespace(self):
        decls = parse_source(
            "namespace Outer\n"
            "namespace Inner\n"
            "\n"
            "mutual\n"
            "  def a : Nat := 0\n"
            "end\n"
            "\n"
            "def b : Nat := 0\n"
            "\n"
            "end Inner\n"
            "\n"
            "def c : Nat := 0\n"
            "\n"
            "end Outer\n"
        )
        by_line = {d["line"]: d for d in decls}
        self.assertEqual(by_line[5]["name"], "Outer.Inner.a")
        self.assertEqual(by_line[8]["name"], "Outer.Inner.b")
        self.assertEqual(by_line[12]["name"], "Outer.c")

    def test_repeated_mutual_blocks_keep_namespace(self):
        decls = parse_source(
            "namespace Ns\n"
            "\n"
            "mutual\n"
            "  def a : Nat := 0\n"
            "end\n"
            "\n"
            "mutual\n"
            "  def b : Nat := 0\n"
            "end\n"
            "\n"
            "def c : Nat := 0\n"
            "\n"
            "end Ns\n"
        )
        by_line = {d["line"]: d for d in decls}
        self.assertEqual(by_line[4]["name"], "Ns.a")
        self.assertEqual(by_line[8]["name"], "Ns.b")
        self.assertEqual(by_line[11]["name"], "Ns.c")

    def test_mutual_inside_section_keeps_both(self):
        decls = parse_source(
            "namespace Ns\n"
            "section\n"
            "\n"
            "mutual\n"
            "  def a : Nat := 0\n"
            "end\n"
            "\n"
            "def b : Nat := 0\n"
            "\n"
            "end\n"
            "\n"
            "def c : Nat := 0\n"
            "\n"
            "end Ns\n"
        )
        by_line = {d["line"]: d for d in decls}
        self.assertEqual(by_line[5]["name"], "Ns.a")
        self.assertEqual(by_line[8]["name"], "Ns.b")
        self.assertEqual(by_line[12]["name"], "Ns.c")


if __name__ == "__main__":
    unittest.main()
