"""An inhabited head mentioning the prize predicate is not a certificate.

`in_conclusion_position` rejected a disjunction or iff mentioning
the predicate (`True ∨ P`, `P ↔ P`) but not an occurrence under a
head that is inhabited without it: `Decidable P` is proved by
`Classical.propDecidable _` (only the allowed `Classical.choice`
axiom), and `Option P`/`List P`/`Array P` by `none`/`[]`/`#[]`,
yet the audit certified all of them.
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


class InhabitedHeadConclusionTests(unittest.TestCase):
    def test_inhabited_head_does_not_establish_prize(self):
        for result in ("Decidable (mcaPrize 0)", "Option (mcaPrize 0)",
                       "List (mcaPrize 0)", "Array (mcaPrize 0)",
                       "True ∧ Decidable (mcaPrize 0)",
                       "(Option (mcaPrize 0)) ∧ True",
                       "Option (Option (mcaPrize 0))",
                       "∀ n, Decidable (mcaPrize n)"):
            with self.subTest(result=result):
                self.assertTrue(check(result))

    def test_inhabited_head_elsewhere_is_allowed(self):
        for result in ("mcaPrize 0 ∧ Decidable True",
                       "Decidable True ∧ mcaPrize 0",
                       "mcaPrize 0 ∧ (Option True = none)",
                       "Nonempty (mcaPrize 0)",
                       "mcaPrize 0"):
            with self.subTest(result=result):
                self.assertEqual(check(result), [])


if __name__ == "__main__":
    unittest.main()
