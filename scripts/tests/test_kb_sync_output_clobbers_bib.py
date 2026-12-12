"""sync_from_bib must not write the JSON export over its source .bib.

``--output`` pointing at the same file as ``--bib`` replaced the
bibliography with the generated JSON and exited 0.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"

BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"


class SyncOutputClobbersBibTests(unittest.TestCase):
    def run_sync(self, bib, output):
        return subprocess.run(
            [sys.executable, str(KB / "sync_from_bib.py"),
             "--bib", str(bib), "--output", str(output)],
            capture_output=True, text=True)

    def test_output_equal_to_bib_is_refused_and_bib_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            result = self.run_sync(bib, bib)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(bib.read_text(encoding="utf-8"), BIB)

    def test_distinct_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(tmp) / "references.json"
            result = self.run_sync(bib, output)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
