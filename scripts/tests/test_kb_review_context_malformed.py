"""Tests for malformed generated JSON in review_context."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ReviewMalformedJsonTests(unittest.TestCase):
    def test_top_level_list_is_rejected_clearly(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "references.json"
            path.write_text('["K"]', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "JSON object"):
                review_context.load_json(path)

    def test_top_level_object_still_loads(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "references.json"
            path.write_text('{"entries": {}}', encoding="utf-8")
            self.assertEqual(review_context.load_json(path), {"entries": {}})


if __name__ == "__main__":
    unittest.main()
