#!/usr/bin/env python3
"""A YAML flow collection is not a plain scalar.

committed_artifacts is scaffolded as an inline list (`[]`); filling it
inline with a quoted item containing ': ' is valid YAML, but
lint_plain_yaml_scalars flagged it as an unquoted scalar with ': '.
A plain scalar with ': ' must still be flagged.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FlowCollectionScalarTests(unittest.TestCase):
    def lint_line(self, line):
        path = lint.REPO_ROOT / "docs" / "kb" / "sources" / "K" / "metadata.yml"
        return lint.lint_plain_yaml_scalars(path, [line])

    def test_flow_list_with_quoted_colon_item_passes(self):
        self.assertEqual(
            self.lint_line('committed_artifacts: ["notes: draft.pdf", "scan.pdf"]'),
            [])

    def test_flow_mapping_passes(self):
        self.assertEqual(
            self.lint_line('tags: {kind: paper, note: "x: y"}'), [])

    def test_plain_scalar_with_colon_space_still_flagged(self):
        errors = self.lint_line("notes: a plain: scalar")
        self.assertEqual(len(errors), 1, errors)


if __name__ == "__main__":
    unittest.main()
