"""Paths that denote a tracked file must resolve to its citation entry."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ReviewContextPathTests(unittest.TestCase):
    def test_dotdot_segments_collapse_to_the_tracked_path(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Data/../Basic.lean"),
            "ArkLib/Basic.lean",
        )
        self.assertEqual(
            review_context.normalize_repo_path(r"ArkLib\Data\..\Basic.lean"),
            "ArkLib/Basic.lean",
        )

    def test_infer_keys_through_dotdot_path(self):
        payload = {"files": {"ArkLib/Basic.lean": ["PaperA"]}}
        keys = review_context.infer_keys_from_files(
            ["ArkLib/Data/../Basic.lean"], payload)
        self.assertEqual(keys, {"PaperA"})

    def test_absolute_path_outside_the_repo_cites_nothing(self):
        payload = {"files": {"ArkLib/Basic.lean": ["PaperA"]}}
        outside = str(Path(review_context.REPO_ROOT).parent / "Outside.lean")
        self.assertEqual(
            review_context.infer_keys_from_files([outside], payload), set())

    def test_plain_and_dot_paths_still_resolve(self):
        self.assertEqual(
            review_context.normalize_repo_path("./ArkLib/Basic.lean"),
            "ArkLib/Basic.lean",
        )
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Basic.lean"),
            "ArkLib/Basic.lean",
        )


if __name__ == "__main__":
    unittest.main()
