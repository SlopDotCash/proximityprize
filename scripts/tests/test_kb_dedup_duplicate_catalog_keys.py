"""Regression tests: dedup refuses a catalog with duplicate JSON keys."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates


class DedupDuplicateCatalogKeysTests(unittest.TestCase):
    def run_main(self, catalog_text):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        catalog = Path(tmp.name) / "decls.json"
        output = Path(tmp.name) / "dedup.md"
        catalog.write_text(catalog_text, encoding="utf-8")
        argv = ["find_dedup_candidates.py", "--in", str(catalog),
                "--out", str(output)]
        with mock.patch.object(sys, "argv", argv):
            result = find_dedup_candidates.main()
        return result, output

    def test_duplicate_files_key_is_refused_and_no_report_written(self):
        # Plain json.loads keeps the last `files` object silently, so the
        # report would drop every declaration in the first one.
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            output = Path(tmp) / "dedup.md"
            catalog.write_text('{"files": {}, "files": {}, "stats": {}}',
                               encoding="utf-8")
            argv = ["find_dedup_candidates.py", "--in", str(catalog),
                    "--out", str(output)]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as raised:
                    find_dedup_candidates.main()
            self.assertIn("duplicate key 'files'", str(raised.exception))
            self.assertFalse(output.exists())

    def test_duplicate_nested_key_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            output = Path(tmp) / "dedup.md"
            catalog.write_text(
                '{"files": {"ArkLib/A.lean": {"declarations": [],'
                ' "declarations": []}}, "stats": {}}', encoding="utf-8")
            argv = ["find_dedup_candidates.py", "--in", str(catalog),
                    "--out", str(output)]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as raised:
                    find_dedup_candidates.main()
            self.assertIn("duplicate key 'declarations'",
                          str(raised.exception))
            self.assertFalse(output.exists())

    def test_distinct_keys_still_written(self):
        result, output = self.run_main(
            json.dumps({"files": {}, "stats": {}}))
        self.assertEqual(result, 0)
        self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
