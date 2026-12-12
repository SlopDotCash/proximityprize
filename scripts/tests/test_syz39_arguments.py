"""Argument validation for the SYZ39 bad-prime probe.

The banner printed before the n values were parsed, a bogus value
tracebacked, and a repeated n repeated the whole analysis.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_syz39_sylvester_badprime_structure.py"


class Syz39Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_banner(self):
        for args in [("abc",), ("13", "13"), ("0",), ("-3",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
