"""Holes belong to the type/axiom declaration that contains them.

`DECL_RE` in sorry_census.py only knew
`theorem|lemma|def|instance|example|abbrev|opaque`, so a `sorry` in a
structure field default, a class field, an inductive/coinductive
constructor or an axiom type was attributed to the previous
declaration. That misnames the hole in the census report and in the
(file, decl) baseline keys. The KB catalog already recognises all of
these declaration kinds.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def decls(source: str) -> list[str]:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["decl"] for row in sorry_census.census(root)
                if row["kind"] == "hole"]


class TypeDeclHeadTests(unittest.TestCase):
    def test_holes_attributed_to_containing_type_declaration(self):
        source = (
            "theorem before : True := trivial\n"
            "structure Foo where\n"
            "  x : Nat := sorry\n"
            "class Bar : Prop where\n"
            "  h : True := sorry\n"
            "class inductive Baz : Prop where\n"
            "  | mk : (sorry : Prop) → Baz\n"
            "inductive Qux : Prop where\n"
            "  | mk : (sorry : Prop) → Qux\n"
            "coinductive Corge : Prop where\n"
            "  | mk : (sorry : Prop) → Corge\n"
            "axiom ax : (sorry : Prop)\n"
        )
        self.assertEqual(
            decls(source),
            [
                "structure Foo",
                "class Bar",
                "class inductive Baz",
                "inductive Qux",
                "coinductive Corge",
                "axiom ax",
            ],
        )

    def test_theorem_hole_unchanged(self):
        self.assertEqual(
            decls("theorem t : False := sorry\n"), ["theorem t"])


if __name__ == "__main__":
    unittest.main()
