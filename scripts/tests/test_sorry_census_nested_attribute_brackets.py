import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census


def decls(source):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["decl"] for row in sorry_census.census(root)]


class NestedAttributeBrackets(unittest.TestCase):
    def test_list_argument_attribute_owns_its_hole(self):
        source = (
            "theorem before : True := trivial\n"
            "@[simp [foo]] theorem bar : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem bar"])

    def test_rule_sets_attribute_owns_its_hole(self):
        source = (
            "theorem before : True := trivial\n"
            "@[aesop (rule_sets := [Foo])] theorem bar : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem bar"])

    def test_plain_and_simple_attribute_unchanged(self):
        source = (
            "@[simp] theorem one : True := sorry\n"
            "theorem two : True := sorry\n"
        )
        self.assertEqual(decls(source), ["theorem one", "theorem two"])


if __name__ == "__main__":
    unittest.main()
