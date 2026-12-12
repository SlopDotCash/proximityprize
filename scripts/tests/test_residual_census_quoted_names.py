"""Quoted declaration/namespace names containing spaces must be censused.

`def «Bar Residual» : Prop` is a strict-pattern residual, but the
declaration regex stopped the name at the space inside the guillemets, so
the residual vanished from the census entirely (not even a near miss).
A quoted namespace (`namespace «Foo Bar»`) likewise produced a mangled
fully qualified name, and its `end «Foo Bar»` never popped the frame.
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


class QuotedNamesTest(unittest.TestCase):
    def test_quoted_residual_name_is_censused(self):
        _decls, residuals, near_misses = collect(
            "namespace Foo\n"
            "def «Bar Residual» : Prop := True\n"
            "def BazResidual : Prop := True\n"
            "end Foo\n")
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["Foo.Bar Residual", "Foo.BazResidual"])
        self.assertEqual(near_misses, [])

    def test_quoted_namespace_and_end(self):
        _decls, residuals, _near = collect(
            "namespace «Foo Bar»\n"
            "def BazResidual : Prop := True\n"
            "end «Foo Bar»\n"
            "def QuxResidual : Prop := True\n")
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["Foo Bar.BazResidual", "QuxResidual"])

    def test_dotted_quoted_component(self):
        _decls, residuals, _near = collect(
            "def «Foo.BarResidual» : Prop := True\n")
        self.assertEqual([r["fq_name"] for r in residuals],
                         ["Foo.BarResidual"])


    def test_trailing_comment_on_namespace_section_end(self):
        # Real tree shape: `end FoldRelayRound -- foldRound + relay`
        # (CoreInteractionPhase.lean:140).  The frame must still pop, and a
        # commented namespace/section line must still open its frame.
        _decls, residuals, _near = collect(
            "namespace Foo -- opening comment\n"
            "section Bar -- section comment\n"
            "def BazResidual : Prop := True\n"
            "end Bar -- foldRound + relay\n"
            "end Foo -- closing comment\n"
            "def QuxResidual : Prop := True\n")
        self.assertEqual(
            sorted(r["fq_name"] for r in residuals),
            ["Foo.BazResidual", "QuxResidual"])


if __name__ == "__main__":
    unittest.main()
