"""Argument validation for the mu64 septic character probe.

Abbreviated long options (``--work``, ``--anch``, ``--deg``) were
silently accepted, and out-of-range values (non-positive
``--workers``, an invalid ``--anchor`` pair, ``--minimum-fiber``
above ``--degree``) died in ``require`` with an ``ArithmeticError``
traceback instead of a usage error.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu64_septic_character.py"


class Mu64SepticCharacterArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertEqual(result.returncode, 2, f"args={args} stderr={result.stderr}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_abbreviated_arguments_refused(self):
        for args in [("--work", "2"), ("--anch", "1", "3"),
                     ("--deg", "6"), ("--minimum", "6"), ("--h",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_out_of_range_arguments_refused(self):
        for args in [("--workers", "0"), ("--workers", "-2"),
                     ("--anchor", "0", "0"), ("--anchor", "3", "2"),
                     ("--anchor", "-1", "3"),
                     ("--degree", "6", "--minimum-fiber", "7")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
