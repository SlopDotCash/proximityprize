"""Tests for stale-reporting when generated KB files are missing or malformed."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class CheckGeneratedStaleTests(unittest.TestCase):
    def compare(self, name, expected, filename, content=None):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / filename
            if content is not None:
                path.write_text(content, encoding="utf-8")
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                if filename.endswith(".json"):
                    return check_generated.compare_payload(name, expected, path)
                return check_generated.compare_text(name, expected, path)

    def test_missing_generated_json_reports_stale(self):
        errors = self.compare("sync_from_bib.py", {"count": 1}, "references.json")
        self.assertEqual(len(errors), 1)
        self.assertIn("references.json is out of date", errors[0])

    def test_malformed_generated_json_reports_stale(self):
        errors = self.compare("sync_from_bib.py", {"count": 1}, "references.json", "{not json")
        self.assertEqual(len(errors), 1)
        self.assertIn("references.json is out of date", errors[0])

    def test_missing_generated_text_reports_stale(self):
        errors = self.compare("find_dedup_candidates.py", "report\n", "dedup-report.md")
        self.assertEqual(len(errors), 1)
        self.assertIn("dedup-report.md is out of date", errors[0])

    def test_fresh_generated_json_passes(self):
        errors = self.compare("sync_from_bib.py", {"count": 1}, "references.json", '{"count": 1}')
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
