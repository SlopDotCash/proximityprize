"""Unsafe/nonrec declarations and `class inductive` belong in the catalog."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class UnsafeAndClassInductiveTests(unittest.TestCase):
    def test_unsafe_nonrec_and_class_inductive_are_catalogued(self):
        source = (
            "namespace Demo\n"
            "unsafe def unsafeThing : Nat := 1\n"
            "nonrec def nonrecThing : Nat := 2\n"
            "private unsafe def privateUnsafeThing : Nat := 3\n"
            "class inductive Baz where\n"
            "  | mk\n"
            "def plainThing : Nat := 4\n"
            "end Demo\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            decls = extract_declarations.parse_file(path)
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [
                ("def", "Demo.unsafeThing"),
                ("def", "Demo.nonrecThing"),
                ("def", "Demo.privateUnsafeThing"),
                ("class inductive", "Demo.Baz"),
                ("def", "Demo.plainThing"),
            ],
        )


if __name__ == "__main__":
    unittest.main()
