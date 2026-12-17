"""Anonymous and priority-carrying instance providers must be censused.

Lean instances need no name (`instance : FooResidual := ...`, used in the
tree, e.g. ArkLib/Commitments/Functional/Hachi/Params.lean) and may carry a
priority (`instance (priority := low) foo : FooResidual`, also in the tree).
The declaration regex required a name immediately after `instance`, so both
forms were invisible and a residual discharged by such an instance stayed
reported open.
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


class AnonymousInstanceTest(unittest.TestCase):
    def test_anonymous_instance_discharges(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "instance : FooResidual := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_priority_instance_discharges(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "instance (priority := low) foo : FooResidual := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")
        self.assertEqual(
            [p["name"] for p in residuals[0]["providers"]], ["foo"])

    def test_anonymous_priority_instance_with_binders(self):
        residuals = census(
            "def FooResidual (α : Type) : Prop := True\n"
            "instance (priority := 500) (α : Type) : FooResidual α := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_anonymous_instance_with_binders(self):
        residuals = census(
            "def FooResidual (α : Type) : Prop := True\n"
            "instance (α : Type) : FooResidual α := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_anonymous_providers_have_distinct_names(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "instance : FooResidual := trivial\n"
            "instance (priority := low) : FooResidual := trivial\n")
        self.assertEqual(len({p["name"] for p in residuals[0]["providers"]}), 2)

    def test_nested_attribute_on_priority_instance_keeps_binders(self):
        residuals = census(
            "def FooResidual (α : Type) : Prop := True\n"
            "@[aesop (rule_sets := [Foo])] instance (priority := 500) "
            "(α : Type) : FooResidual α := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_named_instance_still_counts(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "instance foo : FooResidual := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")


if __name__ == "__main__":
    unittest.main()
