"""Tests for knowledge-base review context resolution."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ReviewContextTests(unittest.TestCase):
    def test_normalize_repo_path_posix_slashes(self):
        # Relative with forward slashes
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Data/Basic.lean"),
            "ArkLib/Data/Basic.lean",
        )
        # Relative with backslashes
        self.assertEqual(
            review_context.normalize_repo_path(r"ArkLib\Data\Basic.lean"),
            "ArkLib/Data/Basic.lean",
        )
        # Absolute path within REPO_ROOT
        abs_path = review_context.REPO_ROOT / "ArkLib" / "Data" / "Basic.lean"
        self.assertEqual(
            review_context.normalize_repo_path(str(abs_path)),
            "ArkLib/Data/Basic.lean",
        )

    def test_infer_keys_from_files_with_platform_paths(self):
        citations_payload = {
            "files": {
                "ArkLib/Data/Basic.lean": ["PaperA"],
                "ArkLib/Research/ProximityGap/Core.lean": ["PaperB", "PaperC"],
            }
        }
        # Slashes and backslashes should both resolve to the correct keys
        keys = review_context.infer_keys_from_files(
            [r"ArkLib\Data\Basic.lean", "ArkLib/Research/ProximityGap/Core.lean"],
            citations_payload,
        )
        self.assertEqual(keys, {"PaperA", "PaperB", "PaperC"})

    def test_normalize_repo_path_dotdot_and_outside_repo(self):
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/Data/../Data/Basic.lean"),
            "ArkLib/Data/Basic.lean",
        )
        self.assertIsNone(review_context.normalize_repo_path("../outside.lean"))
        self.assertIsNone(
            review_context.normalize_repo_path(str(review_context.REPO_ROOT.parent / "outside.lean"))
        )
        keys = review_context.infer_keys_from_files(
            ["../outside.lean", "ArkLib/Data/../Data/Basic.lean"],
            {"files": {"ArkLib/Data/Basic.lean": ["PaperA"]}},
        )
        self.assertEqual(keys, {"PaperA"})

    def test_parse_csv_items(self):
        self.assertEqual(
            review_context.parse_csv_items(["key1, key2", "key3"]),
            ["key1", "key2", "key3"],
        )

    def test_unique_in_order(self):
        self.assertEqual(
            review_context.unique_in_order(["b", "a", "b", "c", "a"]),
            ["b", "a", "c"],
        )

    def test_external_refs_fall_back_to_doi(self):
        # Several committed entries (e.g. AGGLZ25) carry a DOI but no URL;
        # dropping them leaves the review with no external reference at all.
        payload = {"entries": {
            "DoiOnly": {"url": "", "doi": "10.19086/aic.2025.8"},
            "Both": {"url": "https://example.org/paper", "doi": "10.1000/xyz"},
            "Neither": {"url": "", "doi": ""},
        }}
        self.assertEqual(
            review_context.build_external_refs(["DoiOnly", "Both", "Neither"], payload),
            ["https://doi.org/10.19086/aic.2025.8", "https://example.org/paper"],
        )

    def test_normalize_repo_path_collapses_dot_segments(self):
        # Equivalent spellings of the same file must normalize identically,
        # or --files lookups silently infer no keys for the dotted spelling.
        self.assertEqual(
            review_context.normalize_repo_path("ArkLib/../ArkLib/AGM/Basic.lean"),
            "ArkLib/AGM/Basic.lean",
        )
        self.assertEqual(
            review_context.normalize_repo_path("./ArkLib/./AGM/Basic.lean"),
            "ArkLib/AGM/Basic.lean",
        )
        citations_payload = {"files": {"ArkLib/AGM/Basic.lean": ["JM24", "LPS24"]}}
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/../ArkLib/AGM/Basic.lean"], citations_payload
            ),
            {"JM24", "LPS24"},
        )

    def test_absolute_path_outside_repo_matches_nothing(self):
        citations_payload = {"files": {"ArkLib/AGM/Basic.lean": ["JM24"]}}
        self.assertEqual(
            review_context.infer_keys_from_files(["/etc/passwd"], citations_payload),
            set(),
        )

    def test_escaping_dotdot_path_matches_nothing(self):
        # A `..` that pops past the repo root must not clamp into an
        # in-repo path: `../ArkLib/...` names a file outside the repo,
        # so it must infer no keys even though the same file exists
        # inside the repo under the plain spelling.
        citations_payload = {"files": {"ArkLib/AGM/Basic.lean": ["JM24", "LPS24"]}}
        for escaping in (
            "../ArkLib/AGM/Basic.lean",
            "ArkLib/../../ArkLib/AGM/Basic.lean",
            "../../ArkLib/AGM/Basic.lean",
        ):
            # normalize_repo_path reports an escaping path as None.
            self.assertIsNone(review_context.normalize_repo_path(escaping), escaping)
            self.assertEqual(
                review_context.infer_keys_from_files([escaping], citations_payload),
                set(),
                escaping,
            )
        # The in-repo spelling still resolves, and a `..` that stays
        # inside the repo still collapses.
        self.assertEqual(
            review_context.infer_keys_from_files(
                ["ArkLib/AGM/Basic.lean"], citations_payload
            ),
            {"JM24", "LPS24"},
        )
        self.assertIsNone(
            review_context.normalize_repo_path("../ArkLib/../ArkLib/AGM/Basic.lean"),
        )


if __name__ == "__main__":
    unittest.main()
