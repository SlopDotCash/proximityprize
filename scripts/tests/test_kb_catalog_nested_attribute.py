"""Regression tests: attributes containing nested brackets or char literals.

The declaration regex ended an attribute at the first ``]`` outside a
string, so ``@[foo [1, 2]] theorem ...`` on one line matched no
declaration at all and the theorem was missing from the catalog. A char
literal containing ``]`` (``@[foo ']']``) did the same.
"""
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


class NestedAttributeTests(unittest.TestCase):
    def test_nested_bracket_attribute_same_line(self):
        self.assertEqual(
            names("@[foo [1, 2]] theorem nestedAttr : True := trivial\n"),
            [("theorem", "nestedAttr")],
        )

    def test_char_literal_bracket_attribute_same_line(self):
        self.assertEqual(
            names("@[foo ']'] theorem charAttr : True := trivial\n"),
            [("theorem", "charAttr")],
        )

    def test_nested_attribute_among_others(self):
        self.assertEqual(
            names("@[simp, foo [1], bar] def someDef : Nat := 1\n"
                  "@[foo [1]] @[simp] theorem twoAttrs : True := trivial\n"),
            [("def", "someDef"), ("theorem", "twoAttrs")],
        )

    def test_plain_and_string_attributes_still_match(self):
        self.assertEqual(
            names("@[simp] theorem plain : True := trivial\n"
                  '@[deprecated "use ] instead"] theorem old : True := trivial\n'),
            [("theorem", "plain"), ("theorem", "old")],
        )


if __name__ == "__main__":
    unittest.main()
