"""An empty build log must not pass the warning gate.

A missing or unreadable log already fails cleanly, but a log with
no build output at all -- an empty file, or one holding only blank
lines, as a truncated capture leaves behind -- matched no warnings
and exited 0, reporting a warning budget that was never checked
against any build output.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/check-warning-log.py"


class EmptyLogTest(unittest.TestCase):
    def run_gate(self, log):
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(log)],
            capture_output=True, text=True)

    def test_empty_log_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("", encoding="utf-8")
            result = self.run_gate(log)
            self.assertEqual(result.returncode, 2)
            self.assertIn("ERROR", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_blank_only_log_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("\n\n  \n", encoding="utf-8")
            result = self.run_gate(log)
            self.assertEqual(result.returncode, 2)
            self.assertIn("ERROR", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_clean_log_still_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo\n", encoding="utf-8")
            result = self.run_gate(log)
            self.assertEqual(result.returncode, 0)

    def test_warning_log_still_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: declaration uses `sorry`\n",
                encoding="utf-8")
            result = self.run_gate(log)
            self.assertEqual(result.returncode, 1)


if __name__ == "__main__":
    unittest.main()
