"""Deeply nested generated KB JSON is stale output, not a traceback.

``compare_payload`` already reports a missing or malformed generated
file as "out of date; regenerate it". A deeply nested JSON document
escaped that handling: ``json.loads`` raises ``RecursionError``, which
is not a ``ValueError``, so the checker crashed instead of naming the
file to regenerate.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class DeeplyNestedGeneratedTests(unittest.TestCase):
    def compare_payload(self, root, content):
        path = root / "references.json"
        path.write_text(content, encoding="utf-8")
        with mock.patch.object(check_generated, "REPO_ROOT", root):
            return check_generated.compare_payload(
                "sync_from_bib.py", {"count": 1}, path)

    def test_deeply_nested_generated_json_reports_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            errors = self.compare_payload(
                Path(tmp), "[" * 10000 + "]" * 10000)
            self.assertEqual(len(errors), 1)
            self.assertIn("references.json is out of date", errors[0])

    def test_fresh_generated_json_still_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(
                self.compare_payload(Path(tmp), '{"count": 1}'), [])


if __name__ == "__main__":
    unittest.main()
