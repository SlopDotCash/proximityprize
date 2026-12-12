"""Regression tests: attribute strings containing `]` in the catalog."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from extract_declarations import parse_file


def names(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "X.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["kind"], d["name"]) for d in parse_file(path)]


class AttributeBracketTests(unittest.TestCase):
    def test_bracket_inside_attribute_string(self):
        self.assertEqual(
            names('@[deprecated "use ] instead"] theorem oldThm : True := trivial\n'),
            [("theorem", "oldThm")],
        )

    def test_plain_attribute_still_matches(self):
        self.assertEqual(
            names("@[simp] theorem simpThm : True := trivial\n"),
            [("theorem", "simpThm")],
        )

    def test_multiple_attributes_with_string(self):
        self.assertEqual(
            names('@[simp, deprecated "see [1]"] def oldDef : Nat := 1\n'),
            [("def", "oldDef")],
        )


if __name__ == "__main__":
    unittest.main()
