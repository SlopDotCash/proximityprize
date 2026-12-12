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

    def test_duplicate_key_generated_json_reports_stale(self):
        errors = self.compare(
            "sync_from_bib.py", {"count": 1}, "references.json", '{"count": 999, "count": 1}'
        )
        self.assertEqual(len(errors), 1)
        self.assertIn("references.json is out of date", errors[0])

    def test_fresh_generated_json_passes(self):
        errors = self.compare("sync_from_bib.py", {"count": 1}, "references.json", '{"count": 1}')
        self.assertEqual(errors, [])


class LoadJsonTest(unittest.TestCase):
    def write_json(self, text: str) -> Path:
        tmp = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
        tmp.write(text)
        tmp.close()
        self.addCleanup(Path(tmp.name).unlink)
        return Path(tmp.name)

    def test_duplicate_top_level_key_is_rejected(self):
        path = self.write_json('{"count": 999, "count": 1}')
        with self.assertRaises(ValueError):
            check_generated.load_json(path)

    def test_duplicate_nested_key_is_rejected(self):
        path = self.write_json('{"entries": {"a": 1, "a": 2}}')
        with self.assertRaises(ValueError):
            check_generated.load_json(path)

    def test_plain_json_loads(self):
        path = self.write_json('{"count": 1, "entries": {"a": 2}}')
        self.assertEqual(check_generated.load_json(path), {"count": 1, "entries": {"a": 2}})


if __name__ == "__main__":
    unittest.main()
