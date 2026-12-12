"""JSON true and 1.0 are not the integer 1 the generator writes.

compare_payload used Python equality, where True == 1 and 1.0 == 1,
so a hand-edited generated file with {"count": true} passed the
freshness check as up to date.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class CheckGeneratedBoolCountTests(unittest.TestCase):
    def compare(self, expected, content):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "references.json"
            path.write_text(content, encoding="utf-8")
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                return check_generated.compare_payload(
                    "sync_from_bib.py", expected, path)

    def test_boolean_count_is_stale(self):
        errors = self.compare({"count": 1}, '{"count": true}')
        self.assertEqual(len(errors), 1)
        self.assertIn("references.json is out of date", errors[0])

    def test_float_count_is_stale(self):
        errors = self.compare({"count": 1}, '{"count": 1.0}')
        self.assertEqual(len(errors), 1)

    def test_nested_boolean_is_stale(self):
        errors = self.compare(
            {"entries": {"a": 1}}, '{"entries": {"a": true}}')
        self.assertEqual(len(errors), 1)

    def test_integer_count_stays_fresh(self):
        self.assertEqual(self.compare({"count": 1}, '{"count": 1}'), [])


if __name__ == "__main__":
    unittest.main()
