"""A same-line attribute with nested brackets must not hide a declaration.

`@[simp [Foo.bar]] def FooResidual : Prop := True` (likewise
`@[aesop (rule_sets := [Foo])] theorem ...`) carries a bracketed list
inside the attribute.  The declaration regex matched an attribute as
`@\\[[^\\]]*\\]`, stopping at the inner `]`, so a declaration sharing the
line with such an attribute vanished from the census entirely.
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


class NestedAttributeTest(unittest.TestCase):
    def test_nested_bracket_attribute_on_residual(self):
        residuals = census(
            "@[simp [Foo.bar]] def FooResidual : Prop := True\n")
        self.assertEqual([r["fq_name"] for r in residuals], ["FooResidual"])

    def test_nested_bracket_attribute_on_provider(self):
        residuals = census(
            "def FooResidual : Prop := True\n"
            "@[aesop (rule_sets := [Foo])] theorem foo_holds : FooResidual := trivial\n")
        self.assertEqual(residuals[0]["status"], "discharged")

    def test_plain_attribute_still_works(self):
        residuals = census("@[simp] def FooResidual : Prop := True\n")
        self.assertEqual([r["fq_name"] for r in residuals], ["FooResidual"])


if __name__ == "__main__":
    unittest.main()
