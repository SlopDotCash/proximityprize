"""A braced ``{others}`` et-al marker is not an author.

Exports that brace-protect the marker (``Smith, John and {others}``)
listed a fictitious author ``{others}`` in references.json, where the
plain ``and others`` spelling is already dropped.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common  # noqa: E402


class SplitAuthorsBracedOthersTests(unittest.TestCase):
    def test_braced_others_is_et_al(self):
        self.assertEqual(
            common.split_authors("Smith, John and {others}"),
            ["Smith, John"])
        self.assertEqual(
            common.split_authors("Smith, John and {Others}"),
            ["Smith, John"])
        self.assertEqual(
            common.split_authors("Smith, John and Doe, Jane and { others }"),
            ["Smith, John", "Doe, Jane"])

    def test_braced_corporate_author_stays(self):
        self.assertEqual(
            common.split_authors("{Smith and Wesson} and Doe, Jane"),
            ["{Smith and Wesson}", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Smith, John and {Others Inc.}"),
            ["Smith, John", "{Others Inc.}"])

    def test_plain_others_still_et_al(self):
        self.assertEqual(
            common.split_authors("Smith, John and others"), ["Smith, John"])


if __name__ == "__main__":
    unittest.main()
