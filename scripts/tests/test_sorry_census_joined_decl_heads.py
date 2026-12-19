"""Guillemet-joined declaration heads own their holes in the census.

Lean accepts a quoted name joined to its declaration keyword
(`theorem«foo»`): « is a token boundary, the same spelling
`lean_lexer._IMPORT_LINE` allows after `import` (`import«Foo»`).
DECL_RE required whitespace between the keyword and the name, so a
joined head declared nothing and its hole was attributed to the
previous declaration (which also breaks baseline matching, keyed by
(file, decl)). A joined `class inductive«CI»` was even read as a
class named `inductive`.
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


class JoinedDeclHeads(unittest.TestCase):
    def test_joined_theorem_owns_its_hole(self) -> None:
        source = (
            "theorem before : True := trivial\n"
            "theorem«after» : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem «after»"])

    def test_joined_lemma_def_and_axiom(self) -> None:
        source = (
            "lemma«aux» : True := sorry\n"
            "def«f» : Nat := sorry\n"
        )
        self.assertEqual(decls(source), ["lemma «aux»", "def «f»"])

    def test_joined_class_inductive_is_not_a_class_named_inductive(self) -> None:
        source = (
            "class inductive«CI» where\n"
            "  | mk : CI := sorry\n"
        )
        self.assertEqual(decls(source), ["class inductive «CI»"])

    def test_joined_dotted_name(self) -> None:
        source = "theorem«A».b : True := sorry\n"
        self.assertEqual(decls(source), ["theorem «A».b"])

    def test_joined_under_modifier_and_attribute(self) -> None:
        source = (
            "private theorem«hidden» : True := sorry\n"
            "@[simp] theorem«simped» : True := sorry\n"
        )
        self.assertEqual(
            decls(source), ["theorem «hidden»", "theorem «simped»"])

    def test_spaced_and_wrapped_forms_unchanged(self) -> None:
        source = (
            "theorem plain : True := sorry\n"
            "theorem «spaced» : True := sorry\n"
            "theorem\n"
            "  wrapped : True := sorry\n"
        )
        self.assertEqual(
            decls(source),
            ["theorem plain", "theorem «spaced»", "theorem wrapped"])

    def test_keyword_prefix_identifiers_stay_rejected(self) -> None:
        source = (
            "theorem before : True := trivial\n"
            "theoremFoo : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem before"])

    def test_joined_instance_name_still_read(self) -> None:
        source = "instance«inst» : Inhabited Nat := ⟨sorry⟩\n"
        self.assertEqual(decls(source), ["instance «inst»"])


if __name__ == "__main__":
    unittest.main()
