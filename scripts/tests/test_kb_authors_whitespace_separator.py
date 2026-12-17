#!/usr/bin/env python3
"""BibTeX author separators may use any ASCII whitespace around ``and``.

``split_authors`` only knew the single-space spelling ``" and "``, so a
wrapped author list (``"Smith, John\nand Doe, Jane"``) came back as one
author whose name contains the separator. Only ASCII whitespace is
BibTeX layout (see ``normalize_space``), so a non-breaking space around
``and`` stays content, and a braced corporate author is still one author
even when its protected ``and`` sits across a line break.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class AuthorsWhitespaceSeparatorTests(unittest.TestCase):
    def test_wrapped_author_list_splits(self):
        self.assertEqual(
            common.split_authors("Smith, John\nand Doe, Jane"),
            ["Smith, John", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Smith, John and\nDoe, Jane"),
            ["Smith, John", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Smith, John\r\n\tand\tDoe, Jane"),
            ["Smith, John", "Doe, Jane"])

    def test_existing_forms_unchanged(self):
        self.assertEqual(
            common.split_authors("Smith, John and Doe, Jane and others"),
            ["Smith, John", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Smith, John\nand others"),
            ["Smith, John"])
        self.assertEqual(
            common.split_authors("{Smith\nand Wesson} and Doe, Jane"),
            ["{Smith\nand Wesson}", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Anderson, John and Doe, Jane"),
            ["Anderson, John", "Doe, Jane"])

    def test_non_breaking_space_is_not_a_separator(self):
        self.assertEqual(
            common.split_authors("Smith, John\u00a0and\u00a0Doe, Jane"),
            ["Smith, John\u00a0and\u00a0Doe, Jane"])


if __name__ == "__main__":
    unittest.main()
