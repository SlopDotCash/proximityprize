#!/usr/bin/env python3
"""BibTeX `and others` is an et-al marker, not an author named "others".

The committed bibliography already uses it (Guruswami et al.), and
references.json consequently lists a fictitious author "others" for that
entry. split_authors must drop the marker; a braced `{others}` or a real
surname that merely contains the word stays.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class AuthorsOthersTests(unittest.TestCase):
    def test_and_others_is_not_an_author(self):
        self.assertEqual(
            common.split_authors("Guruswami, Venkatesan and others"),
            ["Guruswami, Venkatesan"])
        self.assertEqual(
            common.split_authors("Smith, John and Doe, Jane and others"),
            ["Smith, John", "Doe, Jane"])

    def test_only_trailing_others_is_the_marker(self):
        self.assertEqual(
            common.split_authors("others and Smith, John"),
            ["others", "Smith, John"])
        self.assertEqual(
            common.split_authors("Smith, John and others and Doe, Jane"),
            ["Smith, John", "others", "Doe, Jane"])

    def test_real_names_mentioning_others_stay(self):
        self.assertEqual(
            common.split_authors("Others, Jane and Smith, John"),
            ["Others, Jane", "Smith, John"])
        self.assertEqual(common.split_authors("{others}"), ["{others}"])
        self.assertEqual(common.split_authors("{others} and Smith, John"),
                         ["{others}", "Smith, John"])


if __name__ == "__main__":
    unittest.main()
