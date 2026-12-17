from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_cleanroom_audit as audit


def entry():
    return audit.Entry("active", "ArkLib.X", "Foo.thm", "mcaPrize", (), 1)


def output(signature: str) -> str:
    return (f"Foo.thm {signature}\n"
            "'Foo.thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n")


class SumDisjunctionVacuousTest(unittest.TestCase):
    def test_all_vacuous_sum_and_disjunction_are_rejected(self):
        for signature in (
            "(h : False ⊕ False) : mcaPrize 0",
            "(h : Empty ⊕ Fin 0) : mcaPrize 0",
            "(h : ¬True ⊕ PEmpty) : mcaPrize 0",
            "(h : False ∨ False) : mcaPrize 0",
            "(h : ¬True ∨ False) : mcaPrize 0",
            "(h : (False ⊕ False) ∧ True) : mcaPrize 0",
            "(h : True ∧ (False ∨ ¬True)) : mcaPrize 0",
            ": False ⊕ False → mcaPrize 0",
            ": False ∨ False → Nat → mcaPrize 0",
            ": ∀ (h : Empty ⊕ Empty), mcaPrize 0",
            ": ∀ h : False ∨ False, mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(entry(), output(signature))
                self.assertTrue(
                    any("False hypothesis" in e for e in errors), errors)

    def test_inhabited_sum_and_disjunction_still_pass(self):
        for signature in (
            "(h : False ⊕ True) : mcaPrize 0",
            "(h : True ⊕ False) : mcaPrize 0",
            "(h : Empty ⊕ Nat) : mcaPrize 0",
            "(h : False ∨ True) : mcaPrize 0",
            "(h : True ∨ False) : mcaPrize 0",
            "(h : False ∨ ¬False) : mcaPrize 0",
            "(h : (False ⊕ False) → True) : mcaPrize 0",
            "(h : False ↔ False) : mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                self.assertEqual(
                    audit.check_signature(entry(), output(signature)), [])


if __name__ == "__main__":
    unittest.main()
