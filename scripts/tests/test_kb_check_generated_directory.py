"""A directory squatting on a generated file reports stale, not a crash.

Missing or malformed generated JSON already reports "out of date;
regenerate it", but a directory at the generated path raised
``IsADirectoryError`` out of the freshness check as a traceback.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class CheckGeneratedDirectoryTests(unittest.TestCase):
    def compare(self, name, expected, filename):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / filename
            path.mkdir()
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                if filename.endswith(".json"):
                    return check_generated.compare_payload(name, expected, path)
                return check_generated.compare_text(name, expected, path)

    def test_directory_at_generated_json_reports_stale(self):
        errors = self.compare("sync_from_bib.py", {"count": 1},
                              "references.json")
        self.assertEqual(len(errors), 1)
        self.assertIn("references.json is out of date", errors[0])

    def test_directory_at_generated_text_reports_stale(self):
        errors = self.compare("find_dedup_candidates.py", "report\n",
                              "dedup-report.md")
        self.assertEqual(len(errors), 1)
        self.assertIn("dedup-report.md is out of date", errors[0])


if __name__ == "__main__":
    unittest.main()
