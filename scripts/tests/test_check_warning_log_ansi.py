"""Colourised warning lines still count against the warning budget."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class WarningLogAnsiTests(unittest.TestCase):
    def test_ansi_coloured_warnings_match(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            log = Path(tmp_name) / "build.log"
            log.write_bytes(
                b"\x1b[33mwarning: ArkLib/Foo.lean:2:1: coloured\x1b[0m\n"
                b"\x1b[1mwarning\x1b[0m: ArkLib/Bar.lean:3:1: split\n"
                b"warning: ArkLib/Baz.lean:4:1: plain\n")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(log),
                 "--path-prefix", "ArkLib/"],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("Found 3 matching warnings", result.stderr)
            self.assertNotIn("\x1b", result.stderr)


if __name__ == "__main__":
    unittest.main()
