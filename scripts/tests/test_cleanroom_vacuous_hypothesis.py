"""A `¬True` or empty-type hypothesis is as vacuous as a `False` one.

The clean-room audit rejects declarations whose conclusion follows from a
`False` binder/premise/forall, but the same laundering spelled `¬True`
(or `Not True`, `Empty`, `PEmpty`, `Fin 0`) passed `check_signature` clean
in every position.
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


class VacuousHypothesisTest(unittest.TestCase):
    def test_not_true_hypothesis_is_rejected_everywhere(self):
        for signature in (
            "(h : ¬True) : mcaPrize 0",
            "{h : ¬ True} : mcaPrize 0",
            "(h : Not True) : mcaPrize 0",
            ": ¬True → mcaPrize 0",
            ": (¬True) → Nat → mcaPrize 0",
            ": ∀ (h : ¬True), mcaPrize 0",
            ": ∀ h : ¬True, mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(entry(), output(signature))
                self.assertTrue(
                    any("False hypothesis" in e for e in errors), errors)

    def test_empty_type_hypothesis_is_rejected_everywhere(self):
        for signature in (
            "(h : Empty) : mcaPrize 0",
            "{h : PEmpty} : mcaPrize 0",
            "(h : Fin 0) : mcaPrize 0",
            ": Empty → mcaPrize 0",
            ": (Fin 0) → Nat → mcaPrize 0",
            ": ∀ (h : Empty), mcaPrize 0",
            ": ∀ h : Fin 0, mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(entry(), output(signature))
                self.assertTrue(
                    any("False hypothesis" in e for e in errors), errors)

    def test_real_hypotheses_still_pass(self):
        for signature in (
            "(h : ¬False) : mcaPrize 0",
            "(h : True) : mcaPrize 0",
            "(h : ¬True → True) : mcaPrize 0",
            ": ¬False → mcaPrize 0",
            "(h : Fin 1) : mcaPrize 0",
            "(h : Empty → True) : mcaPrize 0",
            "(h : Fin 0 → True) : mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                self.assertEqual(
                    audit.check_signature(entry(), output(signature)), [])

    def test_multi_binder_forall_is_rejected(self):
        # The vacuous binder need not be alone or first, and may be implicit:
        # every binder before the comma is a hypothesis of the conclusion.
        for signature in (
            ": ∀ (h : Empty) (n : Nat), mcaPrize 0",
            ": ∀ (n : Nat) (h : Empty), mcaPrize 0",
            ": ∀ {h : Empty}, mcaPrize 0",
            ": ∀ {h : Empty} (n : Nat), mcaPrize 0",
            ": ∀ (n : Nat) {h : Fin 0}, mcaPrize 0",
            ": ∀ ⦃h : PEmpty⦄ (n : Nat), mcaPrize 0",
            ": ∀ (h k : ¬True) (n : Nat), mcaPrize 0",
            ": ∀ h k : Empty, mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(entry(), output(signature))
                self.assertTrue(
                    any("False hypothesis" in e for e in errors), errors)

    def test_real_forall_binders_still_pass(self):
        for signature in (
            ": ∀ (n : Nat) (m : Nat), mcaPrize 0",
            ": ∀ {n : Nat} (h : ¬False), mcaPrize 0",
            ": ∀ (h : Fin 1) (n : Nat), mcaPrize 0",
            ": ∀ (h : Empty → True) (n : Nat), mcaPrize 0",
            ": ∀ (n : Nat) (h : ¬True → True), mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                self.assertEqual(
                    audit.check_signature(entry(), output(signature)), [])


if __name__ == "__main__":
    unittest.main()
