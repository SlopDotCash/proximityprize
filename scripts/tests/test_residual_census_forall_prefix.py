"""A result quantified in nine or more `∀` groups keeps its head.

`strip_forall_prefix` stripped at most eight leading `∀ ...,` groups and
returned the ninth group as if it were the result. Every caller that reads
the stripped head then misclassified the declaration: `result_head`
reported the head `∀` instead of the residual, so a theorem that only
relates to a residual behind nine groups was not recorded as related;
`type_head_last` reported no head, so a hypothesis binder whose type is
quantified in nine groups and concludes in a known proposition was not
recognised as a proof assumption (the `coupling`-style binder
`looks_like_proof_assumption` exists to catch); and `is_prop_valued`
rejected a `Prop` codomain behind nine groups, dropping that family from
the proposition vocabulary. Eight groups worked, so the boundary is
exactly the old cap.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


def quantified(groups: int, body: str) -> str:
    return "".join(f"∀ x{i} : Nat, " for i in range(1, groups + 1)) + body


class ForallPrefixTest(unittest.TestCase):
    def test_strips_every_leading_group(self):
        for groups in (1, 8, 9, 12):
            self.assertEqual(
                residual_census.strip_forall_prefix(
                    quantified(groups, "FooResidual x1")),
                "FooResidual x1")

    def test_result_head_survives_nine_groups(self):
        self.assertEqual(
            residual_census.result_head(quantified(9, "FooResidual x1")),
            "FooResidual")

    def test_type_head_last_survives_nine_groups(self):
        self.assertEqual(
            residual_census.type_head_last(quantified(9, "FooBound x1")),
            "FooBound")

    def test_prop_codomain_survives_nine_groups(self):
        self.assertTrue(residual_census.is_prop_valued(quantified(9, "Prop")))
        self.assertFalse(residual_census.is_prop_valued(quantified(9, "Type")))

    def test_quantified_hypothesis_binder_is_a_proof_assumption(self):
        self.assertTrue(residual_census.looks_like_proof_assumption(
            ["coupling"], quantified(9, "FooBound x1"), {"FooBound"}))

    def test_group_without_comma_still_fails_closed(self):
        self.assertEqual(residual_census.strip_forall_prefix("∀ x : Nat"), "")
        self.assertEqual(
            residual_census.strip_forall_prefix(
                quantified(9, "FooResidual x1") + ", ∀ y : Nat"),
            "FooResidual x1, ∀ y : Nat")


if __name__ == "__main__":
    unittest.main()
