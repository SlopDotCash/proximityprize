"""Tests for dedup report output paths outside the repository."""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates


class DedupOutputPathTests(unittest.TestCase):
    def test_documented_tmp_output_path_does_not_crash_after_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "decls.json"
            source.write_text(json.dumps({"files": {}, "stats": {}}), encoding="utf-8")
            output = root / "dedup.md"
            stdout = io.StringIO()
            with mock.patch.object(
                sys, "argv",
                ["find_dedup_candidates.py", "--in", str(source), "--out", str(output)],
            ), redirect_stdout(stdout):
                self.assertEqual(find_dedup_candidates.main(), 0)
            self.assertTrue(output.is_file())
            self.assertIn(str(output), stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
