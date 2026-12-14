import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census


def collect(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "A.lean").write_text(source, encoding="utf-8")
        return residual_census.collect(root)


class CompoundNamespaceTest(unittest.TestCase):
    def test_closed_one_component_at_a_time(self):
        decls, residuals, _near = collect(
            "namespace Outer\n"
            "namespace Foo.Bar\n"
            "def BazResidual : Prop := True\n"
            "end Bar\n"
            "theorem mid_holds : True := trivial\n"
            "end Foo\n"
            "theorem outer_holds : True := trivial\n"
            "end Outer\n"
        )
        self.assertEqual(
            [d["fq_name"] for d in decls],
            ["Outer.Foo.Bar.BazResidual", "Outer.Foo.mid_holds", "Outer.outer_holds"],
        )
        self.assertEqual([r["fq_name"] for r in residuals], ["Outer.Foo.Bar.BazResidual"])

    def test_closed_all_at_once_unchanged(self):
        decls, residuals, _near = collect(
            "namespace Foo.Bar\n"
            "def BazResidual : Prop := True\n"
            "end Foo.Bar\n"
            "def MidResidual : Prop := True\n"
        )
        self.assertEqual(
            [r["fq_name"] for r in residuals], ["Foo.Bar.BazResidual", "MidResidual"]
        )

    def test_quoted_compound_component(self):
        decls, residuals, _near = collect(
            "namespace Foo.«a.b»\n"
            "def BazResidual : Prop := True\n"
            "end «a.b»\n"
            "def MidResidual : Prop := True\n"
            "end Foo\n"
        )
        self.assertEqual(
            [r["fq_name"] for r in residuals], ["Foo.a.b.BazResidual", "Foo.MidResidual"]
        )

    def test_equivalent_quoted_names_close_the_same_frames(self):
        _, residuals, _ = collect(
            "namespace Outer.Usual.«Nested»\n"
            "end «Usual».Nested\n"
            "def MidResidual : Prop := True\n"
            "end Outer\n"
        )
        self.assertEqual([r["fq_name"] for r in residuals], ["Outer.MidResidual"])

    def test_public_section_inside_compound_namespace(self):
        decls, residuals, _near = collect(
            "namespace Foo.Bar\n"
            "public section\n"
            "def InsideResidual : Prop := True\n"
            "end\n"
            "def AfterResidual : Prop := True\n"
            "end Foo.Bar\n"
        )
        self.assertEqual(
            [r["fq_name"] for r in residuals],
            ["Foo.Bar.InsideResidual", "Foo.Bar.AfterResidual"],
        )


if __name__ == "__main__":
    unittest.main()
