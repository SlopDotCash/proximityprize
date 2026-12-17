"""Tests for YAML comment lines in the plain-scalar lint."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class LintYamlCommentTests(unittest.TestCase):
    def test_comment_line_with_colons_is_not_a_scalar(self):
        path = lint.REPO_ROOT / "docs" / "kb" / "papers" / "K.md"
        errors = lint.lint_plain_yaml_scalars(
            path,
            ["bibkey: K", "# note: see: this", "title: ok"],
        )
        self.assertEqual(errors, [])

    def test_unquoted_scalar_with_colon_space_still_flagged(self):
        path = lint.REPO_ROOT / "docs" / "kb" / "papers" / "K.md"
        errors = lint.lint_plain_yaml_scalars(path, ["title: a: b"])
        self.assertEqual(len(errors), 1)


if __name__ == "__main__":
    unittest.main()
