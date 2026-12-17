"""Input validation for the sponsor Paley full-spectrum checker.

Missing/non-executable signs/full binaries trace-backed from
subprocess, and naming the same file for both roles was accepted
until its output failed to parse as the other program's.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/check_sponsor_paley_full_spectrum.py"


class SponsorPaleySpectrumInputs(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120,
                                cwd=PROBE.parent)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_binaries_refused_before_checking(self):
        with tempfile.TemporaryDirectory() as directory:
            plain = Path(directory) / "plain"; plain.write_text("x")
            exe = Path(directory) / "exe"; exe.write_text("#!/bin/sh\n")
            exe.chmod(0o755)
            alias = Path(directory) / "alias"
            alias.hardlink_to(exe)
            absent = str(Path(directory) / "absent")
            for args in [(absent, str(exe)), (str(exe), absent),
                         (str(plain), str(exe)), (str(exe), str(plain)),
                         (str(exe), str(alias)), (str(exe), str(exe)), (directory, str(exe))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
