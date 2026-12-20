"""Sorry census must attribute a hole to the last same-line declaration.

Lean parses commands sequentially, so a second declaration may follow the
first on the same line, or follow a same-line `namespace`/`variable ... in`
command. The census anchored declaration headers to the line start and
attributed by line only, so those headers were invisible and their holes
were credited to the previous declaration (breaking baseline matching keyed
by (file, decl)).
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def kinds(source: str) -> list[tuple[str, str, str]]:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        folder = root / "ArkLib"
        folder.mkdir()
        (folder / "Probe.lean").write_text(source, encoding="utf-8")
        rows = sorry_census.census(root)
    return [(row["token"], row["kind"], row["decl"]) for row in rows]


class SorryCensusSequentialCommands(unittest.TestCase):
    def test_second_same_line_declaration_owns_its_sorry(self):
        self.assertEqual(
            kinds("theorem a : True := trivial theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem b")])

    def test_header_after_same_line_namespace(self):
        self.assertEqual(
            kinds("namespace Foo theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem b")])

    def test_header_after_same_line_variable_in(self):
        self.assertEqual(
            kinds("variable (n : Nat) in theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem b")])

    def test_attribute_header_mid_line(self):
        self.assertEqual(
            kinds("theorem a : True := trivial @[simp] theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem b")])

    def test_modifier_header_mid_line(self):
        self.assertEqual(
            kinds("theorem a : True := trivial private theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem b")])

    def test_header_after_the_sorry_does_not_steal_it(self):
        self.assertEqual(
            kinds("theorem a : True := sorry theorem b : True := trivial\n"),
            [("sorry", "hole", "theorem a")])

    def test_two_sorries_two_same_line_declarations(self):
        self.assertEqual(
            kinds("theorem a : True := sorry theorem b : True := sorry\n"),
            [("sorry", "hole", "theorem a"), ("sorry", "hole", "theorem b")])

    def test_anonymous_example_mid_line(self):
        self.assertEqual(
            kinds("theorem a : True := trivial example : True := sorry\n"),
            [("sorry", "hole", "example")])

    def test_quoted_keyword_name_is_no_header(self):
        # `«example»` is an ordinary identifier reference, not a header.
        self.assertEqual(
            kinds("def x : Nat := «example» + sorry\n"),
            [("sorry", "hole", "def x")])

    def test_header_in_line_comment_declares_nothing(self):
        self.assertEqual(
            kinds("theorem a : True := trivial -- theorem b : True := sorry\n"),
            [("sorry", "doc", "theorem a")])


if __name__ == "__main__":
    unittest.main()
