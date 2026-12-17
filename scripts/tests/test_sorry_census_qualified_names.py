"""Qualified `sorry`/`admit` names are references, not proof holes.

`sorry` and `admit` are keywords only unqualified: a declaration named
`sorry` in a namespace is referenced as `Foo.sorry`, and a structure
field named `sorry` is projected as `s.sorry` — both elaborate no axiom
(checked against the pinned Lean). The census matched the bare word
after a dot and reported those references as live holes, failing the
`--fail-on-holes` gate on clean code. `sorryAx` after a dot stays a
hole (`_root_.sorryAx` is the kernel axiom), as does a bare `sorry`.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def holes(source: str) -> list[str]:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["token"] for row in sorry_census.census(root)
                if row["kind"] == "hole"]


class QualifiedNames(unittest.TestCase):
    def test_qualified_and_field_references_are_not_holes(self):
        source = (
            "namespace Foo\n"
            "def «sorry» : Nat := 1\n"
            "def «admit» : Nat := 2\n"
            "end Foo\n"
            "def x : Nat := Foo.sorry + Foo.admit\n"
            "structure S where\n"
            "  «sorry» : Nat\n"
            "def y (s : S) : Nat := s.sorry\n"
            "def n : Lean.Name := `sorry\n"
        )
        self.assertEqual(holes(source), [])

    def test_bare_and_root_qualified_holes_still_count(self):
        self.assertEqual(
            holes("theorem t : False := sorry\n"), ["sorry"])
        self.assertEqual(
            holes("def x : Nat := _root_.sorryAx\n"), ["sorryAx"])


if __name__ == "__main__":
    unittest.main()
