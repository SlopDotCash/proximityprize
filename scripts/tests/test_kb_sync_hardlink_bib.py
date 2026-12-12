#!/usr/bin/env python3
"""sync_from_bib must not write over a hard link to its source .bib.

The output-equals-bib guard compared resolved paths, so an --output
hard-linked to the bibliography (a different path, the same inode)
passed it and the JSON export truncated the .bib it was built from.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"


class SyncHardlinkBibTests(unittest.TestCase):
    def run_sync(self, bib, output):
        return subprocess.run(
            [sys.executable, str(KB / "sync_from_bib.py"),
             "--bib", str(bib), "--output", str(output)],
            capture_output=True, text=True)

    def test_hardlinked_output_is_refused_and_bib_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(tmp) / "references.json"
            output.hardlink_to(bib)
            result = self.run_sync(bib, output)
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
