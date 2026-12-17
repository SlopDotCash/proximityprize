"""A subset hypothesis binder is proof-like, like membership or `≤`.

`PROPOSITION_MARKERS` in residual_census.py knew `∈`/`∉`/`≠` and the
comparison operators, but not the subset family `⊆`/`⊂`/`⊇`/`⊃` --
although `_has_relation` and `BOUNDED_BINDER_OPS` in the same module
already list them as relations. A provider assuming
`(coupling : s ⊆ t)` under a non-`h` name was therefore recorded as
a uniform discharge instead of a conditional reduction.
"""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census as census


def statuses(code):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        source = root / "ArkLib" / "Probe.lean"
        source.parent.mkdir()
        source.write_text(code, encoding="utf-8")
        declarations, residuals, _ = census.collect(root)
        census.find_providers(declarations, residuals)
        return {r["name"]: r["status"] for r in residuals}


class SubsetBinderTests(unittest.TestCase):
    def test_subset_family_is_proposition_shaped(self):
        for typ in ("s ⊆ t", "s ⊂ t", "s ⊇ t", "s ⊃ t"):
            with self.subTest(typ=typ):
                self.assertTrue(
                    census.looks_like_proof_assumption(["coupling"], typ))
        for typ in ("s ⊔ t", "Finset Nat"):
            with self.subTest(typ=typ):
                self.assertFalse(
                    census.looks_like_proof_assumption(["coupling"], typ))

    def test_provider_assuming_subset_is_conditional(self):
        for op in ("⊆", "⊂", "⊇", "⊃"):
            with self.subTest(op=op):
                self.assertEqual(
                    statuses(
                        "def FooResidual : Prop := True\n"
                        "theorem foo_holds (s t : Finset Nat) "
                        f"(coupling : s {op} t) : FooResidual := trivial\n"),
                    {"FooResidual": "open"})

    def test_data_binder_still_discharges(self):
        self.assertEqual(
            statuses(
                "def FooResidual : Prop := True\n"
                "theorem foo_holds (coupling : Finset Nat) : "
                "FooResidual := trivial\n"),
            {"FooResidual": "discharged"})


if __name__ == "__main__":
    unittest.main()
