"""Holes under repeated attributes and quoted names own their decl.

DECL_RE allowed a single ``@[...]`` group and captured the name as
the next whitespace-free token, so ``@[simp] @[grind] theorem foo``
attributed its hole to the previous declaration and
``theorem «foo bar»`` was recorded as ``theorem «foo`` -- both break
baseline matching, keyed by (file, decl). The residual census
already reads both forms.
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


class DeclHeaderForms(unittest.TestCase):
    def test_repeated_attribute_groups_own_their_hole(self):
        source = (
            "theorem before : True := trivial\n"
            "@[simp] @[grind] theorem foo : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem foo"])

    def test_quoted_name_with_spaces_owns_its_hole(self):
        source = (
            "theorem «foo bar» : True := sorry\n"
            "theorem Ns.«baz qux» : True := sorry\n"
        )
        self.assertEqual(
            decls(source), ["theorem «foo bar»", "theorem Ns.«baz qux»"])

    def test_plain_declaration_unchanged(self):
        self.assertEqual(
            decls("theorem plain : True := sorry\n"), ["theorem plain"])


if __name__ == "__main__":
    unittest.main()
