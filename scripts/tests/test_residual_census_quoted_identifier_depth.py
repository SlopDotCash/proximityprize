"""A guillemet-quoted identifier is one name atom in every depth scan.

Lean names may be quoted (`«(»`, `«x:y»`, `«a∧b»`), and the brackets,
colons and connectives inside the quotes are part of the name. The
census depth scans counted them as syntax: the `:` in a provider
binder `«x:y»` was taken as the binder colon, so its `False` type
read as `y» : False`, the binder looked like ordinary data, and the
provider discharged its residual unconditionally. A binder named
`«(»` hid the signature colon outright, dropping the declaration's
result type, and a quoted `|` was mistaken for a match arm.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census as rc


def census_status(source: str) -> tuple[str, str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = rc.collect(root)
        rc.find_providers(decls, residuals)
    assert len(residuals) == 1, residuals
    providers = residuals[0]["providers"]
    return residuals[0]["status"], providers[0]["verdict"] if providers else ""


class ResidualQuotedIdentifierDepthTest(unittest.TestCase):
    def test_depth_helpers_skip_quoted_identifiers(self):
        self.assertEqual(rc.split_top_level_once("«x:y» : False", ":"),
                         ("«x:y» ", " False"))
        self.assertEqual(rc.binder_groups("(«(» : False)"),
                         [("(", "«(» : False", ")")])
        self.assertEqual(rc.matching_close("(«(»)", 0), 4)
        self.assertEqual(rc.depth0_index("«x→y» → Prop", "→"), 6)
        self.assertEqual(rc.split_top_level("«a∧b» ∧ Prop", "∧"),
                         ["«a∧b» ", " Prop"])
        self.assertEqual(rc.scope_limit("«fun» ∧ P"), len("«fun» ∧ P"))
        self.assertEqual(rc.flatten_top_level("(«(») x"), "      x")
        self.assertEqual(rc.group_entries("(", "«x:y» : False"),
                         [{"opener": "(", "name": "«x:y»", "type": "False"}])
        self.assertEqual(rc.result_head("«Foo:Residual»"), "Foo:Residual")
        self.assertEqual(rc.residual_arguments("Foo «(» x"),
                         [(None, "«(»"), (None, "x")])
        self.assertEqual(rc._strip_attributes("@[«x]y»] def foo")[0], " def foo")

    def test_signature_bounds_skip_quoted_identifiers(self):
        self.assertEqual(rc.split_signature(" («(» : Nat) : Prop := x"),
                         (" («(» : Nat) ", " Prop "))
        # A quoted `|` is part of a name, not a match arm.
        self.assertEqual(rc._signature_bounds(" : «a|b» → Prop := x"),
                         (1, 16, False))

    def test_quoted_colon_provider_does_not_discharge(self):
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\n"
            "theorem fooProvider («x:y» : False) : FooResidual := «x:y».elim\n")
        self.assertEqual(status, "open")
        self.assertEqual(verdict, "conditional")

    def test_plain_provider_controls(self):
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\n"
            "theorem fooProvider (h : False) : FooResidual := h.elim\n")
        self.assertEqual((status, verdict), ("open", "conditional"))
        status, verdict = census_status(
            "def FooResidual : Prop := True\n\n"
            "theorem fooProvider («xy» : False) : FooResidual := «xy».elim\n")
        self.assertEqual((status, verdict), ("open", "conditional"))


if __name__ == "__main__":
    unittest.main()
