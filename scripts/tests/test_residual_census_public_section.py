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


class PublicSectionTest(unittest.TestCase):
    def check(self, section_line: str, end_line: str):
        decls, residuals, _near = collect(
            "namespace Foo\n"
            + section_line
            + "def InsideResidual : Prop := True\n"
            + end_line
            + "def BarResidual : Prop := True\n"
            "theorem after_holds : BarResidual := trivial\n"
            "end Foo\n"
        )
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["Foo.BarResidual", "Foo.InsideResidual"],
        )
        self.assertEqual(
            [d["fq_name"] for d in decls if d["name"] == "after_holds"],
            ["Foo.after_holds"],
        )

    def test_public_section_does_not_pop_namespace(self):
        self.check("public section\n", "end\n")

    def test_exposed_public_section_does_not_pop_namespace(self):
        self.check("@[expose] public section\n", "end\n")

    def test_named_public_section_does_not_pop_namespace(self):
        self.check("public section Named\n", "end Named\n")


if __name__ == "__main__":
    unittest.main()
