"""Conclusions nested past the old walk caps still reach the census.

`conclusion_atoms` recursed with a depth cap of 32: a conclusion nested
under 33 parenthesised implications or conjunctions came back as kind
"other", so a provider whose residual sat that deep was never recorded
and the residual stayed open. `negated_atoms` carried a fuel of 16: a
refutation target behind sixteen `∀` groups (or arrow/disjunction
layers) silently returned no targets, so the refutation was never
recorded either. Both walks only ever recurse on strict substrings, so
neither cap is needed for termination.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


def nested_arrow(groups: int) -> str:
    s = "FooResidual x"
    for i in range(groups, 0, -1):
        s = f"(P{i} → {s})"
    return s


def nested_conjunction(groups: int) -> str:
    s = "FooResidual x"
    for i in range(groups, 0, -1):
        s = f"(A{i} ∧ {s})"
    return s


def quantified(groups: int, body: str) -> str:
    return "".join(f"∀ x{i} : Nat, " for i in range(1, groups + 1)) + body


class DeepConclusionTest(unittest.TestCase):
    def test_residual_behind_33_implications_is_an_atom(self):
        atoms = residual_census.conclusion_atoms(nested_arrow(33))
        self.assertEqual(
            [(a["kind"], a["text"]) for a in atoms],
            [("atom", "FooResidual x")])
        self.assertEqual(len(atoms[0]["premises"]), 33)

    def test_residual_behind_33_conjunctions_is_an_atom(self):
        atoms = residual_census.conclusion_atoms(nested_conjunction(33))
        self.assertEqual(
            [(a["kind"], a["text"]) for a in atoms][-1],
            ("atom", "FooResidual x"))
        self.assertTrue(all(a["kind"] == "atom" for a in atoms))

    def test_shallow_conclusions_unchanged(self):
        atoms = residual_census.conclusion_atoms("A ∧ B ∧ FooResidual x")
        self.assertEqual(
            [(a["kind"], a["text"]) for a in atoms],
            [("atom", "A"), ("atom", "B"), ("atom", "FooResidual x")])
        atoms = residual_census.conclusion_atoms("P → FooResidual x")
        self.assertEqual(atoms[0]["kind"], "atom")
        self.assertEqual(atoms[0]["premises"], ["P"])

    def test_negated_target_behind_16_forall_groups(self):
        targets = residual_census.negated_atoms(
            quantified(16, "FooResidual x1"))
        self.assertEqual([atom for atom, _ in targets], ["FooResidual x1"])
        self.assertEqual(len(targets[0][1]), 16)

    def test_negated_target_behind_20_forall_groups(self):
        targets = residual_census.negated_atoms(
            quantified(20, "FooResidual x1"))
        self.assertEqual([atom for atom, _ in targets], ["FooResidual x1"])


    def test_negated_target_past_recursion_limit(self):
        # 1200 `∀` layers: the recursive walk raised RecursionError here
        # instead of returning the target.
        targets = residual_census.negated_atoms(
            quantified(1200, "FooResidual x1"))
        self.assertEqual([atom for atom, _ in targets], ["FooResidual x1"])
        self.assertEqual(len(targets[0][1]), 1200)

    def test_negated_shallow_targets_unchanged(self):
        self.assertEqual(
            residual_census.negated_atoms("FooResidual x"), [("FooResidual x", [])])
        self.assertEqual(residual_census.negated_atoms("A ∧ B"), [])
        self.assertEqual(residual_census.negated_atoms("¬ FooResidual x"), [])


if __name__ == "__main__":
    unittest.main()
