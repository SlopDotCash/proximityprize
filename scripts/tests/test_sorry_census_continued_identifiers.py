"""Identifiers continuing through a prime, bang or question mark are not holes.

Lean identifier characters include ``'``, ``!`` and ``?``, so
``def x'sorry``, ``def y!admit`` and ``def z?mkSorry`` each declare one
ordinary name. The census bounded its tokens with ``\b``, which sits
between ``'``/``!``/``?`` and the following letter, so it reported the
tail of each name as a live hole and failed the gate on clean code.
A bare ``sorry`` and a qualified ``sorryAx`` stay holes.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def holes(source):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["token"] for row in sorry_census.census(root)
                if row["kind"] == "hole"]


class ContinuedIdentifiers(unittest.TestCase):
    def test_prime_bang_and_question_names_are_not_holes(self):
        source = (
            "def x'sorry : Nat := 1\n"
            "def y!admit : Nat := 2\n"
            "def z?mkSorry : Nat := 3\n"
            "def w'sorryAx : Nat := 4\n"
        )
        self.assertEqual(holes(source), [])

    def test_bare_and_qualified_holes_still_count(self):
        self.assertEqual(holes("theorem t : False := sorry\n"), ["sorry"])
        self.assertEqual(holes("def x : Nat := _root_.sorryAx\n"), ["sorryAx"])
        self.assertEqual(
            holes("def x : Nat := Lean.Elab.Term.mkSorry\n"), ["mkSorry"])


if __name__ == "__main__":
    unittest.main()
