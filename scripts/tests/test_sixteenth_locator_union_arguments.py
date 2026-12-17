"""Sixteenth locator union checker argument validation.

The checker built its ArgumentParser without allow_abbrev=False, so
argparse silently accepted unambiguous abbreviations of its long
options: ``--work 3`` ran as ``--workers 3``, ``--controls`` as
``--controls-only`` (skipping the production census), ``--gain`` as
``--gain-five-cap`` (switching to the allocation-bound mode), and
``--h`` printed help. A truncated or mistyped flag therefore ran a
different computation than the documented reproduction commands in
docs/research/proximity-gap/sixteenth-locator-union.md instead of
reporting a usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/check_sixteenth_locator_union.py"


class SixteenthLocatorUnionArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def test_abbreviated_arguments_refused(self):
        for args in [("--work", "3"), ("--worker", "3"),
                     ("--controls",), ("--controls-o",),
                     ("--gain",), ("--gain-five",),
                     ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, '')
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--workers", result.stdout)
                self.assertIn("--controls-only", result.stdout)
                self.assertIn("--gain-five-cap", result.stdout)


if __name__ == "__main__":
    unittest.main()
