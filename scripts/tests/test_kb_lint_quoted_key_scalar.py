"""A quoted YAML key containing ': ' must not false-positive the scalar lint.

lint_plain_yaml_scalars split on the first colon, so for
``"a: b": "c: d"`` it read the value as ``b": "c: d`` -- unquoted and
containing ': ' -- and flagged a perfectly quoted field.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = lint.REPO_ROOT / "docs" / "kb" / "papers" / "X.md"


class QuotedKeyScalarTests(unittest.TestCase):
    def test_quoted_key_and_value_pass(self):
        for line in ('"a: b": "c: d"', "'a: b': 'c: d'", '"bibkey": "K"'):
            with self.subTest(line=line):
                self.assertEqual(lint.lint_plain_yaml_scalars(PAGE, [line]), [])

    def test_unquoted_value_still_flagged(self):
        for line in ('"a: b": c: d', "title: c: d"):
            with self.subTest(line=line):
                self.assertEqual(
                    len(lint.lint_plain_yaml_scalars(PAGE, [line])), 1)


if __name__ == "__main__":
    unittest.main()
