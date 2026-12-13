"""A FIFO/device warning log or inventory must fail the gate, not hang it.

check-warning-log.py read both inputs with Path.read_text, which blocks
forever on a FIFO with no writer (the gate hangs until the CI timeout
instead of failing cleanly) and reads a character device such as
/dev/null as an empty log that passes with "No matching warnings found."
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/check-warning-log.py"


@unittest.skipUnless(hasattr(os, "mkfifo"), "needs os.mkfifo")
class NonRegularInputTest(unittest.TestCase):
    def run_gate(self, *args):
        # A timeout turns the old FIFO hang into a test failure instead
        # of a hung test run.
        return subprocess.run(
            [sys.executable, str(SCRIPT), *map(str, args)],
            capture_output=True, text=True, timeout=30)

    def test_fifo_log_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            fifo = Path(directory) / "build.log"
            os.mkfifo(fifo)
            result = self.run_gate(fifo)
            self.assertEqual(result.returncode, 2)
            self.assertIn("not a regular file", result.stderr)
            self.assertNotIn("No matching warnings found.", result.stdout)
            self.assertNotIn("Traceback", result.stderr)

    def test_fifo_inventory_is_a_clean_gate_error(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: declaration uses `sorry`\n",
                encoding="utf-8")
            fifo = Path(directory) / "inventory.json"
            os.mkfifo(fifo)
            result = self.run_gate(log, "--source-inventory", fifo)
            self.assertEqual(result.returncode, 1)
            self.assertIn("not a regular file", result.stderr)
            self.assertNotIn("No matching warnings found.", result.stdout)
            self.assertNotIn("Traceback", result.stderr)

    def test_regular_log_and_inventory_still_work(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: declaration uses `sorry`\n",
                encoding="utf-8")
            inventory = Path(directory) / "inventory.json"
            inventory.write_text(
                '{"files": ["ArkLib/Foo.lean"]}', encoding="utf-8")
            result = self.run_gate(log, "--source-inventory", inventory)
            self.assertEqual(result.returncode, 1)
            self.assertIn("Found 1 matching warnings", result.stderr)

            clean = Path(directory) / "clean.log"
            clean.write_text("Built ArkLib.Foo\n", encoding="utf-8")
            result = self.run_gate(clean, "--source-inventory", inventory)
            self.assertEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
