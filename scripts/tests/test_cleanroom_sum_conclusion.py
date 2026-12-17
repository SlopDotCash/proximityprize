"""A sum mentioning the prize predicate is not a completion certificate.

`in_conclusion_position` rejected a disjunction or iff mentioning
the predicate (`True ∨ P`, `P ↔ P`) but not the type-level
disjunction: `True ⊕ P` is proved by `Sum.inl trivial` without
establishing `P`, yet the audit certified it.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_cleanroom_audit as audit


ENTRY = audit.Entry("active", "Init", "candidate", "mcaPrize", (), 1)


def check(result):
    return audit.check_signature(
        ENTRY,
        f"candidate : {result}\n"
        "'candidate' does not depend on any axioms\n")


class SumConclusionTests(unittest.TestCase):
    def test_sum_does_not_establish_prize(self):
        for result in ("True ⊕ mcaPrize 0", "mcaPrize 0 ⊕ True",
                       "True ∧ (True ⊕ mcaPrize 0)",
                       "(True ⊕ mcaPrize 0) ∧ True",
                       "∀ n, True ⊕ mcaPrize n"):
            with self.subTest(result=result):
                self.assertTrue(check(result))

    def test_sum_in_other_conjunct_is_allowed(self):
        for result in ("mcaPrize 0 ∧ (True ⊕ True)",
                       "(True ⊕ True) ∧ mcaPrize 0",
                       "mcaPrize 0"):
            with self.subTest(result=result):
                self.assertEqual(check(result), [])


if __name__ == "__main__":
    unittest.main()
