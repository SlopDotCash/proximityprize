"""Refuse unknown and abbreviated arguments to the probe mu128 balanced weight probe."""

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu128_balanced_weight.py"


@unittest.skipUnless(importlib.util.find_spec("flint") is not None, "probe imports python-flint at module level")
class Mu128BalancedWeightArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_arguments_refused(self):
        for args in [('--rat',), ('--fie', '1'), ('--rev',)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertIn("unrecognized arguments", result.stderr, f"args={args}")

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("usage:", result.stdout)
        self.assertIn('Verify all balanced weight-two', result.stdout)


if __name__ == "__main__":
    unittest.main()
