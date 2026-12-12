"""Holes in `meta def` / `unsafe def` belong to those declarations.

DECL_RE only knew private/protected/noncomputable/partial/scoped, so a
sorry inside a `meta def` (the tree has several, e.g. the unexpanders in
ArkLib/Data/Classes/Slice.lean) or an `unsafe def` was attributed to the
previous declaration — which also breaks baseline matching, keyed by
(file, decl). The modifier list now matches residual_census.py's DECL_RE.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def decls(source: str) -> list[str]:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["decl"] for row in sorry_census.census(root)]


class DeclModifiers(unittest.TestCase):
    def test_meta_and_unsafe_defs_own_their_holes(self) -> None:
        source = (
            "theorem before : True := trivial\n"
            "meta def expandIt : Nat := sorry\n"
            "unsafe def castIt : Nat := sorry\n"
        )
        self.assertEqual(decls(source), ["def expandIt", "def castIt"])

    def test_public_and_local_modifiers(self) -> None:
        source = (
            "public theorem pubThm : True := sorry\n"
            "local theorem locThm : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem pubThm", "theorem locThm"])

    def test_plain_declaration_unchanged(self) -> None:
        self.assertEqual(
            decls("theorem plain : True := sorry\n"), ["theorem plain"])


if __name__ == "__main__":
    unittest.main()
