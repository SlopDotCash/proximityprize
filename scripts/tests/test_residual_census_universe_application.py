"""A provider applying a residual with explicit universes must be seen.

`theorem t (α : Type u) : FooResidual.{u} α` applies the residual with an
explicit universe suffix.  The head-identifier scan stopped at the `{`, so
the head read as `FooResidual.` and its last component was empty: the
provider (and a refutation `¬ FooResidual.{u} α`) never matched the census
row, leaving a discharged residual reported open.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


def census(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = residual_census.collect(root)
        residual_census.find_providers(decls, residuals)
        return residuals


class UniverseApplicationTest(unittest.TestCase):
    def test_universe_applied_provider_discharges(self):
        residuals = census(
            "def FooResidual.{u} (α : Type u) : Prop := True\n"
            "theorem foo_holds.{u} (α : Type u) : FooResidual.{u} α := trivial\n")
        self.assertEqual(len(residuals), 1)
        self.assertEqual(residuals[0]["status"], "discharged")
        self.assertEqual(
            [p["name"] for p in residuals[0]["providers"]], ["foo_holds"])

    def test_universe_applied_refutation_counts(self):
        residuals = census(
            "def FooResidual.{u} (α : Type u) : Prop := True\n"
            "theorem foo_not.{u} (α : Type u) : ¬ FooResidual.{u} α := by\n"
            "  intro h\n")
        self.assertEqual(residuals[0]["status"], "refuted")

    def test_plain_application_still_counts(self):
        residuals = census(
            "def FooResidual (α : Type) : Prop := True\n"
            "theorem foo_holds (α : Type) : FooResidual α := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")


if __name__ == "__main__":
    unittest.main()
