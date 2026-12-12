"""A quoted section name must open (and close) its census frame.

`section «My Section»` is a valid Lean section name, but the section regex
took the name as a single whitespace-free token, so the frame never opened.
Its `end «My Section»` then popped the enclosing namespace frame instead,
and every following declaration lost its namespace prefix in the census
(providers after the section no longer resolved against their residual).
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


class QuotedSectionTest(unittest.TestCase):
    def test_quoted_section_does_not_pop_namespace(self):
        decls, residuals, _near = collect(
            "namespace N\n"
            "section «My Section»\n"
            "def FooResidual : Prop := True\n"
            "end «My Section»\n"
            "theorem foo_holds : FooResidual := trivial\n"
            "end N\n"
            "def BarResidual : Prop := True\n")
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["BarResidual", "N.FooResidual"])
        self.assertEqual(
            [d["fq_name"] for d in decls if d["name"] == "foo_holds"],
            ["N.foo_holds"])

    def test_plain_section_still_works(self):
        _decls, residuals, _near = collect(
            "namespace N\n"
            "section S\n"
            "def FooResidual : Prop := True\n"
            "end S\n"
            "end N\n")
        self.assertEqual([r["fq_name"] for r in residuals], ["N.FooResidual"])


if __name__ == "__main__":
    unittest.main()
