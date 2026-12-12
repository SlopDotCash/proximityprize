"""Anonymous and wrapped declaration headers own their holes in the census.

The census documents the containing declaration as the nearest preceding
`theorem|lemma|def|instance|example|abbrev|opaque` header, but DECL_RE
required a name on the same line as the keyword. An anonymous
`example : True := sorry` or `instance : Inhabited Nat := ⟨sorry⟩`
therefore attributed its hole to the previous declaration (which also
breaks baseline matching, keyed by (file, decl)), and so did a header
whose name wraps to the next line (`theorem\\n  after : True := sorry`).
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


class DeclForms(unittest.TestCase):
    def test_anonymous_example_and_instance_own_their_holes(self) -> None:
        source = (
            "theorem before : True := trivial\n"
            "example : True := sorry\n"
            "instance : Inhabited Nat := ⟨sorry⟩\n"
        )
        self.assertEqual(decls(source), ["example", "instance"])

    def test_wrapped_declaration_name_owns_its_hole(self) -> None:
        source = (
            "theorem before : True := trivial\n"
            "theorem\n"
            "  after : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem after"])

    def test_named_example_and_instance_unchanged(self) -> None:
        source = (
            "example namedExample : True := sorry\n"
            "instance namedInstance : Inhabited Nat := ⟨sorry⟩\n"
        )
        self.assertEqual(
            decls(source), ["example namedExample", "instance namedInstance"])


if __name__ == "__main__":
    unittest.main()
