"""probe_seven_columns probe argument validation.

The probe takes no arguments. With argparse's default abbreviation, a
truncated flag such as ``--hel`` was silently accepted as ``--help``
(exit 0), so a mistyped invocation looked like a deliberate help request
instead of being refused like every other unknown argument.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_seven_columns.py"


class ProbeSevenColumnsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_abbreviated_and_unknown_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",), ("--bogus",), ("extra",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_optimized_run_refused(self):
        # python -O strips the probe's 14 verification asserts, so
        # the probe must refuse instead of running unchecked;
        # --help still works because the guard runs after parsing.
        result = subprocess.run(
            [sys.executable, "-O", str(PROBE)],
            capture_output=True, text=True, timeout=60,
            cwd=PROBE.parent)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("assertions enabled", result.stderr)
        result = subprocess.run(
            [sys.executable, "-O", str(PROBE), "--help"],
            capture_output=True, text=True, timeout=60,
            cwd=PROBE.parent)
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
