"""Regression tests: review_context finds .MD pages and metadata.yaml."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ReviewContextCaseTests(unittest.TestCase):
    def refs(self, files):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in files:
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("x", encoding="utf-8")
            with mock.patch.object(review_context, "REPO_ROOT", root):
                return review_context.build_repo_refs(["K"])

    def test_uppercase_page_and_yaml_metadata(self):
        self.assertEqual(
            self.refs(["docs/kb/papers/K.MD", "docs/kb/sources/K/metadata.yaml"]),
            ["docs/kb/papers/K.MD", "docs/kb/sources/K/metadata.yaml"],
        )

    def test_canonical_spellings_still_found(self):
        self.assertEqual(
            self.refs(["docs/kb/papers/K.md", "docs/kb/sources/K/metadata.yml"]),
            ["docs/kb/papers/K.md", "docs/kb/sources/K/metadata.yml"],
        )

    def test_other_keys_page_not_matched(self):
        self.assertEqual(self.refs(["docs/kb/papers/Other.MD"]), [])


if __name__ == "__main__":
    unittest.main()
