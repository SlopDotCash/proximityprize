"""A percent-encoded file path must still infer its citation keys.

Paths copied from a GitHub URL spell spaces (and other characters)
percent-encoded; normalize_repo_path already strips line anchors and
``?plain=`` suffixes from such spellings but left ``Foo%20Bar.lean``
encoded, so it never matched the citation map's ``Foo Bar.lean``.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class PercentPathTests(unittest.TestCase):
    def test_percent_encoded_path_normalizes(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%20Bar.lean"),
            "ArkLib/Foo Bar.lean")
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo%20Bar.lean#L7"),
            "ArkLib/Foo Bar.lean")

    def test_percent_encoded_path_infers_keys(self):
        payload = {"files": {"ArkLib/Foo Bar.lean": ["Smith2020"]}}
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/Foo%20Bar.lean"], payload),
            {"Smith2020"})

    def test_encoded_escape_still_rejected(self):
        self.assertIsNone(
            review_context.normalize_repo_path("%2e%2e/Foo.lean"))


if __name__ == "__main__":
    unittest.main()
