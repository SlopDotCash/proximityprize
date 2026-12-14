"""BibTeX author separators and the et-al marker are case-insensitive.

Exports spell the separator ``AND`` / ``And`` and the marker
``Others`` / ``OTHERS``; the splitter only recognised lowercase
``and`` / ``others``, so such a list became one author whose name
contains the separator, or gained a fictitious author "Others".
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common  # noqa: E402


class SplitAuthorsCaseTests(unittest.TestCase):
    def test_uppercase_separator_splits(self):
        self.assertEqual(
            common.split_authors("Smith, John AND Doe, Jane"),
            ["Smith, John", "Doe, Jane"])

    def test_mixed_case_separator_splits(self):
        self.assertEqual(
            common.split_authors("Smith, John And Doe, Jane"),
            ["Smith, John", "Doe, Jane"])

    def test_capitalised_others_is_et_al(self):
        self.assertEqual(
            common.split_authors("Smith, John and Others"), ["Smith, John"])
        self.assertEqual(
            common.split_authors("Smith, John AND OTHERS"), ["Smith, John"])

    def test_braced_corporate_author_stays_one(self):
        self.assertEqual(
            common.split_authors("{Smith AND Wesson} and Doe, Jane"),
            ["{Smith AND Wesson}", "Doe, Jane"])


if __name__ == "__main__":
    unittest.main()
