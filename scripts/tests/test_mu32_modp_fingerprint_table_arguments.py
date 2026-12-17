"""Argument validation for the mu32 mod-p fingerprint table probe.

Extra arguments were ignored and the output table was written anyway
exiting 0; a missing argument died with an IndexError traceback, and
an odd N (or one not dividing P-1, or a P whose 2-adic valuation is
below the required 24) died in a bare assert instead of being refused
before any file was written.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu32_modp_fingerprint_table.py"
P = "469762049"  # prime, v2(P-1) = 26


class Mu32ModpFingerprintTableArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_invalid_arguments_refused_without_writing(self):
        cases = [
            (P, "32", "EXTRA"),
            (P, "7"),
            (P, "0"),
            (P, "34"),
            ("97", "32"),
        ]
        for args in cases:
            with self.subTest(args=args), tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp) / "table.txt"
                result = self.run_probe(args[0], args[1], str(output), *args[2:])
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertFalse(output.exists())
                self.assertNotIn("Traceback", result.stderr)

    def test_missing_argument_refused(self):
        result = self.run_probe(P)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertNotIn("Traceback", result.stderr)

    def test_valid_arguments_still_write_table(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "table.txt"
            result = self.run_probe(P, "32", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_text().splitlines()[0], "32 26")


if __name__ == "__main__":
    unittest.main()
