"""Argument validation for the G139 Phi-collision witness verifier.

A custom n=0 divided by zero and p <= 1 tracebacked in pow, while
--label alone and --witness-json combined with custom flags were
silently ignored (the default witness file was verified instead).
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/verify_g139_phi_collision_witness.py"
CUSTOM = ("--n", "64", "--p", "17318209", "--g", "2",
          "--r", "1", "--s", "2", "--u-exp", "1")


class VerifyG139Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=30)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        return result

    def test_bad_arguments_refused_cleanly(self):
        for args in [("--n", "0", "--p", "97", "--g", "2",
                      "--r", "1", "--s", "2", "--u-exp", "1"),
                     ("--n", "64", "--p", "1", "--g", "2",
                      "--r", "1", "--s", "2", "--u", "1"),
                     ("--n", "64", "--p", "0", "--g", "2",
                      "--r", "1", "--s", "2", "--u", "1"),
                     ("--n", "8", "--p", "81", "--g", "4",
                      "--r", "1", "--s", "2", "--u-exp", "1"),
                     ("--label", "mine"), (*CUSTOM, "--label", "")]:
            with self.subTest(args=args):
                self.assert_refused(*args)
        result = self.assert_refused("--witness-json", "/nonexistent.json",
                                     *CUSTOM)
        self.assertIn("--witness-json", result.stderr)


if __name__ == "__main__":
    unittest.main()
