#!/usr/bin/env python3
"""Review-context paths copied with any query/fragment still resolve.

normalize_repo_path stripped only `#L<line>` fragments and
`?plain=` queries, so a path copied as `Foo.lean#section` or
`Foo.lean?raw=1` never matched the citation map and inferred no
keys. Encoded `#`/`?` in a filename (`%23`/`%3F`) must survive:
suffix stripping happens before percent-decoding.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context

PAYLOAD = {"files": {"ArkLib/Foo.lean": ["Smith2020"],
                     "ArkLib/Foo#Bar.lean": ["Jones2021"]}}


class PathSuffixTests(unittest.TestCase):
    def test_section_fragment_and_query_stripped(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean#section"),
            "ArkLib/Foo.lean")
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean?raw=1"),
            "ArkLib/Foo.lean")
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/Foo.lean?raw=1#section"], PAYLOAD),
            {"Smith2020"})

    def test_delimiters_inside_query_or_fragment(self):
        for suffix in ("?next=/doc?raw=1", "#section#details", "?q=?t#section#anchor"):
            with self.subTest(suffix=suffix):
                self.assertEqual(
                    review_context.normalize_repo_path("ArkLib/Foo.lean" + suffix),
                    "ArkLib/Foo.lean",
                )

    def test_encoded_delimiters_survive(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%23Bar.lean"),
            "ArkLib/Foo#Bar.lean")
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/Foo%23Bar.lean#L7"], PAYLOAD),
            {"Jones2021"})

    def test_existing_forms_unchanged(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean?plain=1#L7"),
            "ArkLib/Foo.lean")
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean:7:3"),
            "ArkLib/Foo.lean")
        self.assertIsNone(review_context.normalize_repo_path("../Foo.lean#x"))


if __name__ == "__main__":
    unittest.main()
