"""An unnamed instance arrow binder `[C] -> P` is a binder, not a premise.

`arrow_binder` required a top-level colon inside the single binder group,
so `[C] -> P` fell through to the premise list while the `forall` path
already read the same `[C]` as an instance entry (`group_entries` gives a
nameless `[` group an instance entry).  A provider whose result carries
the residual's own instance as an arrow binder was therefore recorded
with a result premise and judged conditional instead of discharging.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census
from residual_census import arrow_binder, conclusion_atoms, negated_atoms


def census(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = residual_census.collect(root)
        residual_census.find_providers(decls, residuals)
        return residuals


HEADER = (
    "class Good : Prop\n"
    "def FooResidual [Good] : Prop := True\n"
)


class ArrowBinderUnit(unittest.TestCase):
    def test_unnamed_instance_arrow_binder(self):
        self.assertEqual(
            arrow_binder("[Good]"),
            [{"opener": "[", "name": None, "type": "Good"}],
        )

    def test_named_instance_arrow_binder_control(self):
        self.assertEqual(
            arrow_binder("[inst : Good]"),
            [{"opener": "[", "name": "inst", "type": "Good"}],
        )

    def test_parenthesised_proposition_is_not_a_binder(self):
        self.assertIsNone(arrow_binder("(0 < 3)"))

    def test_conclusion_atoms_collects_instance_binder(self):
        atoms = conclusion_atoms("[Good] → FooResidual")
        self.assertEqual(len(atoms), 1)
        self.assertEqual(atoms[0]["premises"], [])
        self.assertEqual(
            atoms[0]["binders"],
            [{"opener": "[", "name": None, "type": "Good"}],
        )

    def test_negated_atoms_keep_instance_binder(self):
        self.assertEqual(
            negated_atoms("[Good] → FooResidual"),
            [("FooResidual", [{"opener": "[", "name": None, "type": "Good"}])],
        )


class ArrowInstanceProvider(unittest.TestCase):
    def test_unnamed_instance_arrow_discharges(self):
        residuals = census(
            HEADER + "theorem foo : [Good] → FooResidual := fun _ => trivial\n"
        )
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_forall_instance_control(self):
        residuals = census(
            HEADER + "theorem foo : ∀ [Good], FooResidual := fun _ => trivial\n"
        )
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_named_instance_arrow_control(self):
        residuals = census(
            HEADER
            + "theorem foo : [inst : Good] → FooResidual := fun _ => trivial\n"
        )
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_explicit_hypothesis_arrow_stays_conditional(self):
        residuals = census(
            HEADER + "theorem foo : (h : Good) → FooResidual := fun _ => trivial\n"
        )
        self.assertEqual(residuals[0]["status"], "open")


if __name__ == "__main__":
    unittest.main()
