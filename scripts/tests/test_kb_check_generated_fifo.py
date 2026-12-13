#!/usr/bin/env python3
"""A FIFO squatting on a generated file reports stale, not a hang.

Missing, malformed or directory generated output already reports
"out of date; regenerate it", but ``read_text`` on a FIFO blocks
forever waiting for a writer, so the freshness check never returned.
Only regular files are read now; a symlink to a regular file still is.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import check_generated


class CheckGeneratedFifoTests(unittest.TestCase):
    def compare(self, root, name, expected, filename):
        path = root / filename
        with mock.patch.object(check_generated, "REPO_ROOT", root):
            if filename.endswith(".json"):
                return check_generated.compare_payload(name, expected, path)
            return check_generated.compare_text(name, expected, path)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires named pipes")
    def test_fifo_at_generated_json_reports_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            os.mkfifo(root / "references.json")
            errors = self.compare(root, "sync_from_bib.py", {"count": 1},
                                  "references.json")
            self.assertEqual(len(errors), 1)
            self.assertIn("references.json is out of date", errors[0])

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires named pipes")
    def test_fifo_at_generated_text_reports_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            os.mkfifo(root / "dedup-report.md")
            errors = self.compare(root, "find_dedup_candidates.py",
                                  "report\n", "dedup-report.md")
            self.assertEqual(len(errors), 1)
            self.assertIn("dedup-report.md is out of date", errors[0])

    def test_regular_and_symlinked_files_still_compare(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "references.json").write_text('{"count": 1}\n',
                                                 encoding="utf-8")
            self.assertEqual(
                self.compare(root, "sync_from_bib.py", {"count": 1},
                             "references.json"), [])
            (root / "dedup-report.md").write_text("report\n",
                                                  encoding="utf-8")
            self.assertEqual(
                self.compare(root, "find_dedup_candidates.py", "report\n",
                             "dedup-report.md"), [])
            try:
                (root / "linked.json").symlink_to(root / "references.json")
            except (OSError, NotImplementedError):
                self.skipTest("requires symlinks")
            self.assertEqual(
                self.compare(root, "sync_from_bib.py", {"count": 1},
                             "linked.json"), [])


if __name__ == "__main__":
    unittest.main()
