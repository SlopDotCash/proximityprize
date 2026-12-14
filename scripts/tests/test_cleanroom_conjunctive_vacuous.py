"""A conjunctive vacuous hypothesis is as vacuous as a bare `False` one.

The clean-room audit rejects declarations whose conclusion follows from
a `False`/`¬True`/`Empty` binder, premise or forall, but the same
laundering spelled `False ∧ True` (or `Empty × Nat`) passed
`check_signature` clean in every position.
"""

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


class ConjunctiveVacuousTest(unittest.TestCase):
    def test_conjunctive_vacuous_hypothesis_is_rejected_everywhere(self):
        for signature in (
            "(h : False ∧ True) : mcaPrize 0",
            "(h : False ∧ True = False) : mcaPrize 0",
            "(n : Nat) (h : n = 0 ∧ False) : mcaPrize n",
            "(n : Nat) (h : False ∧ n ≠ 0) : mcaPrize n",
            ": 0 = 0 ∧ False → mcaPrize 0",
            ": True → ∀ (n : Nat), False ∧ True → mcaPrize n",
            ": True → ∀ (h : Empty), True → mcaPrize 0",
            ": True → ∀ (h : False), True → mcaPrize 0",
            ": True → ∀ (n : Nat), ∀ (k : Nat), False → mcaPrize (n+k)",
            ": ∀ h : False ∧ True = False, mcaPrize 0",
            "(h : ((True ∧ False) ∧ True)) : mcaPrize 0",
            "(n : Nat) (h : (n = n) ∧ False) : mcaPrize 0",
            "(x : True) {h : (True ∧ True) ∧ (False ∧ True)} : mcaPrize 0",
            "(h : True ∧ False) : mcaPrize 0",
            "{h : True ∧ ¬True} : mcaPrize 0",
            "(h : Empty × Nat) : mcaPrize 0",
            "(h : (False) ∧ True) : mcaPrize 0",
            ": False ∧ True → mcaPrize 0",
            ": (True ∧ False) → Nat → mcaPrize 0",
            ": ∀ (h : False ∧ True), mcaPrize 0",
            ": ∀ h : True ∧ Empty, mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(entry(), output(signature))
                self.assertTrue(
                    any("False hypothesis" in e for e in errors), errors)

    def test_inhabited_conjunctions_still_pass(self):
        for signature in (
            "(h : True ∧ True) : mcaPrize 0",
            "(h : (False) → True) : mcaPrize 0",
            "(h : (False ∧ True) ∨ True) : mcaPrize 0",
            "(h : ∀ (n : Empty), False) : mcaPrize 0",
            "(h : False ∨ True) : mcaPrize 0",
            "(h : (False ∧ True) → True) : mcaPrize 0",
            "(h : True ∧ (False → True)) : mcaPrize 0",
            "(h : False → True ∧ False) : mcaPrize 0",
            "(h : (False ∧ True) = False) : mcaPrize 0",
            "(h : True ∧ False = False) : mcaPrize 0",
            "(h : ∀ x : Empty, True ∧ False) : mcaPrize 0",
            ": (∀ x : Empty, True ∧ False) → mcaPrize 0",
            ": True → ∀ (x : Nat), (False → True) → mcaPrize x",
            ": True → (∀ (x : Empty), False) → mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                self.assertEqual(
                    audit.check_signature(entry(), output(signature)), [])


if __name__ == "__main__":
    unittest.main()
