"""A residual stated as `: (Prop)` is still a strict-pattern residual.

`def FooResidual : (Prop) := True` is the same declaration as
`def FooResidual : Prop := True` with a parenthesised result type, but the
strict census check compared the result text to exactly `Prop`, so the
residual was demoted to a near miss and left out of the census totals.
A `Prop`-valued family written `def Foo : Nat → (Prop)` was likewise not
recognised as proposition-valued.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


def collect(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(source, encoding="utf-8")
        return residual_census.collect(root)


class ParenthesisedPropTest(unittest.TestCase):
    def test_parenthesised_prop_residual_is_censused(self):
        _decls, residuals, near_misses = collect(
            "def FooResidual : (Prop) := True\n"
            "def BarResidual : ((Prop)) := True\n")
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["BarResidual", "FooResidual"])
        self.assertEqual(near_misses, [])

    def test_parenthesised_prop_family_is_prop_valued(self):
        self.assertTrue(residual_census.is_prop_valued("Nat → (Prop)"))
        self.assertTrue(residual_census.is_prop_valued("(Prop)"))
        self.assertFalse(residual_census.is_prop_valued("Nat → (Type)"))


if __name__ == "__main__":
    unittest.main()
