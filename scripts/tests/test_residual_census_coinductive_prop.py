"""A `coinductive ... : Prop` joins the census prop vocabulary.

`TYPE_DECL_RE`, `PROP_DECL_KINDS` and the type-declaration result
path in residual_census.py knew structure/class/inductive but not
coinductive, so a coinductive Prop never entered `prop_heads`. A
provider assuming it under a non-`h` binder name was then recorded
as a uniform discharge instead of a conditional reduction.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest


class CoinductivePropTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "residual_census",
            Path(__file__).resolve().parents[1] / "residual_census.py")
        self.census = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.census)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def collect(self, body):
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "A.lean").write_text(
            "namespace T\n\n" + body + "\nend T\n", encoding="utf-8")
        return self.census.collect(self.root)

    def test_coinductive_prop_joins_prop_vocabulary(self):
        decls, _, _ = self.collect(
            "coinductive CoindProp : Prop where\n"
            "  | mk : CoindProp\n"
            "coinductive CoindType : Type where\n"
            "  | mk : CoindType\n")
        heads, _ = self.census.prop_vocabulary(decls)
        self.assertIn("CoindProp", heads)
        self.assertNotIn("CoindType", heads)

    def test_provider_assuming_coinductive_prop_is_conditional(self):
        decls, residuals, _ = self.collect(
            "coinductive CoindProp : Prop where\n"
            "  | mk : CoindProp\n"
            "def FooResidual : Prop := True\n"
            "theorem foo_holds (coupling : CoindProp) : FooResidual := trivial\n")
        self.census.find_providers(decls, residuals)
        self.assertEqual(
            {r["name"]: r["status"] for r in residuals},
            {"FooResidual": "open"})


if __name__ == "__main__":
    unittest.main()
