"""Regression tests: dedup --out must not clobber the --in catalog."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates


class DedupOutEqualsInTests(unittest.TestCase):
    def test_same_path_is_refused_and_input_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            original = json.dumps({"files": {}, "stats": {}})
            catalog.write_text(original, encoding="utf-8")
            with mock.patch.object(
                sys, "argv",
                ["find_dedup_candidates.py", "--in", str(catalog),
                 "--out", str(catalog)],
            ):
                with self.assertRaises(SystemExit):
                    find_dedup_candidates.main()
            self.assertEqual(catalog.read_text(encoding="utf-8"), original)

    def test_distinct_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            catalog.write_text(json.dumps({"files": {}, "stats": {}}),
                               encoding="utf-8")
            output = Path(tmp) / "dedup.md"
            with mock.patch.object(
                sys, "argv",
                ["find_dedup_candidates.py", "--in", str(catalog),
                 "--out", str(output)],
            ):
                self.assertEqual(find_dedup_candidates.main(), 0)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
