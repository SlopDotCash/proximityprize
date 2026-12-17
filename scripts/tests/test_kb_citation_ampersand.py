#!/usr/bin/env python3
"""Ampersand-joined bracket citations count both keys.

`[Smith2020, & Jones2021]` already counted both (the leading `&` of
the second segment is stripped), but `[Smith2020 & Jones2021]`
counted only Smith2020: the segment split knew `,`/`;`/`and` but
not `&`, so Jones2021 was swallowed as locator text.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_lean_citations import extract_bracket_keys

KEYS = {"Smith2020", "Jones2021"}


class AmpersandCitationTests(unittest.TestCase):
    def test_ampersand_joined_keys_counted(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020 & Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})

    def test_existing_forms_unchanged(self):
        self.assertEqual(
            extract_bracket_keys("[Smith2020, & Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020 and Jones2021]", KEYS),
            {"Smith2020", "Jones2021"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020, Theorem 4.7]", KEYS),
            {"Smith2020"})


if __name__ == "__main__":
    unittest.main()
