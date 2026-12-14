"""Quoted comma filenames and encoded separators in review context.

``parse_csv_items`` split on every comma, so a CSV-quoted file name
containing a comma (``"ArkLib/Foo,Bar.lean"``) became two bogus
paths and its citation keys were never inferred. Separately,
``normalize_repo_path`` percent-decoded ``%2F`` / ``%5C`` into real
separators, so ``ArkLib/Foo%2FBar.lean`` matched the different file
``ArkLib/Foo/Bar.lean`` in the citation map.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context  # noqa: E402


class CommaFilenameTests(unittest.TestCase):
    def test_quoted_comma_filename_stays_one_item(self):
        self.assertEqual(
            review_context.parse_csv_items(
                ['"ArkLib/Foo,Bar.lean",ArkLib/Baz.lean']),
            ["ArkLib/Foo,Bar.lean", "ArkLib/Baz.lean"])

    def test_plain_csv_still_splits(self):
        self.assertEqual(
            review_context.parse_csv_items(["Smith2020, Doe2021"]),
            ["Smith2020", "Doe2021"])

    def test_quoted_comma_filename_infers_keys(self):
        payload = {"files": {"ArkLib/Foo,Bar.lean": ["Smith2020"]}}
        files = review_context.parse_csv_items(['"ArkLib/Foo,Bar.lean"'])
        self.assertEqual(
            review_context.infer_keys_from_files(files, payload),
            {"Smith2020"})


class EncodedSeparatorTests(unittest.TestCase):
    def test_encoded_slash_is_not_a_separator(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%2FBar.lean"),
            "ArkLib/Foo%2FBar.lean")

    def test_encoded_backslash_is_not_a_separator(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%5CBar.lean"),
            "ArkLib/Foo%5CBar.lean")

    def test_encoded_separator_does_not_match_nested_file(self):
        payload = {"files": {"ArkLib/Foo/Bar.lean": ["Smith2020"]}}
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/Foo%2FBar.lean"], payload),
            set())

    def test_encoded_space_and_escape_still_handled(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%20Bar.lean"),
            "ArkLib/Foo Bar.lean")
        self.assertIsNone(
            review_context.normalize_repo_path("%2e%2e/Foo.lean"))


if __name__ == "__main__":
    unittest.main()
