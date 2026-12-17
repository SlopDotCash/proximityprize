"""A missing/unreadable warning log must fail the gate cleanly.

check-warning-log.py read the log with no error handling, so a missing
file (or a directory) crashed with a FileNotFoundError/
IsADirectoryError traceback instead of the clean gate error its
malformed-inventory path already prints -- and a traceback is exactly
what a CI reader skims past as tool noise.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/check-warning-log.py"


class MissingLogTest(unittest.TestCase):
    def run_gate(self, log):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(log)],
            capture_output=True, text=True)

    def test_missing_log_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_gate(Path(directory) / "missing.log")
            self.assertEqual(result.returncode, 2)
            self.assertIn("ERROR", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_directory_log_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_gate(Path(directory))
            self.assertEqual(result.returncode, 2)
            self.assertIn("ERROR", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_clean_log_still_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo\n", encoding="utf-8")
            result = self.run_gate(log)
            self.assertEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
