"""Every spelling of an empty binder type is recognised as empty.

A provider quantified over an empty type (`(i : Fin 0)`) proves its
residual only vacuously, so the census marks it conditional. Lean
accepts other spellings of the same empty types — `Fin ((0))`,
`Fin (0 : Nat)`, `Fin 00`, `Fin Nat.zero`, `«False»`, `Empty.{u}` —
and matching only the plain spellings let such a provider read as
unconditional, discharging a residual it does not prove. Non-empty
spellings (`Fin 1`, `Fin (0 + 0)`) stay unrecognised.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census


class KnownEmptySpellingsTest(unittest.TestCase):
    def test_plain_spellings_still_recognised(self):
        for typ in ("False", "Empty", "PEmpty", "Fin 0", "Fin (0)", "_root_.False"):
            self.assertTrue(residual_census.known_empty_type(typ), typ)

    def test_alternate_spellings_recognised(self):
        for typ in ("Fin ((0))", "Fin (0 : Nat)", "Fin 00", "Fin Nat.zero",
                    "«False»", "_root_.«False»", "Empty.{u}", "PEmpty.{1}",
                    "«Fin» 0"):
            self.assertTrue(residual_census.known_empty_type(typ), typ)

    def test_non_empty_types_not_recognised(self):
        for typ in ("Fin 1", "Fin (1)", "Nat", "Fin (0 + 0)", "False → True"):
            self.assertFalse(residual_census.known_empty_type(typ), typ)

    def test_vacuous_provider_does_not_discharge(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Probe.lean").write_text(
                "def FooResidual : Prop := True\n\n"
                "theorem foo_of_empty (i : Fin ((0))) : FooResidual := i.elim0\n",
                encoding="utf-8")
            decls, residuals, _near = residual_census.collect(root)
            residual_census.find_providers(decls, residuals)
        self.assertEqual(len(residuals), 1)
        self.assertEqual(residuals[0]["status"], "open")
        self.assertEqual(residuals[0]["providers"][0]["verdict"], "conditional")


if __name__ == "__main__":
    unittest.main()
