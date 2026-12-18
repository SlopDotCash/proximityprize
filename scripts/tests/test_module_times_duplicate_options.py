#!/usr/bin/env python3
"""module_times must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so ``--commit A --commit B``
silently recorded commit B in the cached table and dropped A, and a
repeated ``--root`` likewise re-aimed the update at a different tree
instead of refusing the ambiguous command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/module_times.py"
COMMIT_A = "a" * 40
COMMIT_B = "b" * 40


class ModuleTimesDuplicateOptions(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_duplicate_options_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("", encoding="utf-8")
            table = root / "table.json"
            for duplicate in (
                ["--commit", COMMIT_A, "--commit", COMMIT_B,
                 "--root", str(root)],
                ["--commit", COMMIT_A,
                 "--root", str(root), "--root=" + str(root)],
            ):
                with self.subTest(duplicate=duplicate):
                    result = self.run_probe(
                        "update", str(table), str(log), *duplicate)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn("may only be given once", result.stderr)
                    self.assertFalse(table.exists())

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("", encoding="utf-8")
            table = root / "table.json"
            result = self.run_probe(
                "update", str(table), str(log),
                "--commit", COMMIT_A, "--root", str(root))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(table.is_file())


if __name__ == "__main__":
    unittest.main()
