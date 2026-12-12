"""Regression: --files paths copied with a line anchor still resolve."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context

PAYLOAD = {"files": {"ArkLib/Foo.lean": ["Smith2020"]}}


class FileFragmentTests(unittest.TestCase):
    def test_line_fragment(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean#L7"),
            "ArkLib/Foo.lean")
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/Foo.lean#L7-L9"], PAYLOAD),
            {"Smith2020"})

    def test_query_and_fragment(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean?plain=1#L7"),
            "ArkLib/Foo.lean")

    def test_editor_line_column_suffix(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean:7:3"),
            "ArkLib/Foo.lean")

    def test_absolute_path_with_fragment(self):
        raw = str(review_context.REPO_ROOT / "ArkLib" / "Foo.lean") + "#L7"
        self.assertEqual(review_context.normalize_repo_path(raw), "ArkLib/Foo.lean")

    def test_plain_and_escaping_unchanged(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Foo.lean"),
            "ArkLib/Foo.lean")
        self.assertIsNone(review_context.normalize_repo_path("../Foo.lean#L7"))


if __name__ == "__main__":
    unittest.main()
