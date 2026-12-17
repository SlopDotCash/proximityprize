#!/usr/bin/env python3
"""module_times must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--com`` or ``--ro`` silently updated and overwrote the cached
module-times table instead of refusing the mistyped command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/module_times.py"
COMMIT = "a" * 40


class ModuleTimesAbbrevArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("", encoding="utf-8")
            table = root / "table.json"
            for abbreviated in (
                ["--com", COMMIT, "--root", str(root)],
                ["--commit", COMMIT, "--ro", str(root)],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_probe(
                        "update", str(table), str(log), *abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertFalse(table.exists())

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "build.log"
            log.write_text("", encoding="utf-8")
            table = root / "table.json"
            result = self.run_probe(
                "update", str(table), str(log),
                "--commit", COMMIT, "--root", str(root))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(table.is_file())


if __name__ == "__main__":
    unittest.main()
