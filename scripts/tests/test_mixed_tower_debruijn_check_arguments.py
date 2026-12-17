"""mixed tower debruijn check probe argument validation.

The probe takes no arguments but ignored any that were given: a typo'd flag ran the full probe and printed its verdict as if the requested run had happened."""
import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "docs/kb/mixed-tower-probes/mixed_tower_debruijn_check.py"


class MixedTowerDebruijnCheckArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, '')

    def test_abbreviated_help_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, '')

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)

    @unittest.skipUnless(importlib.util.find_spec("numpy") is not None, "requires numpy")
    def test_valid_run_still_works(self):
        result = self.run_probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotEqual(result.stdout.strip(), '')


if __name__ == "__main__":
    unittest.main()
