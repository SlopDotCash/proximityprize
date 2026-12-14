"""Argument validation for the #466 windowed extremal probe.

--q16 selects the prime for the n16 stage only.  Under --stage n8 an
explicit --q16 was silently ignored (even an invalid one such as 123),
so the run looked like a replication at the requested prime.  Under
--stage all an invalid --q16 was only caught by an assert after the
whole n8 stage had already run.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_466_windowed_extremal.py"


class WindowedExtremalArguments(unittest.TestCase):
    def test_q16_refused_where_it_cannot_apply(self):
        for args in [("--stage", "n8", "--q16", "65617"),
                     ("--stage", "n8", "--q16", "123"),
                     ("--stage", "all", "--q16", "123"),
                     ("--stage", "n16", "--q16", "65539")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("--q16", result.stderr)
                self.assertNotIn("n=8 primes", result.stdout)
                self.assertNotIn("SETTING", result.stdout)

    def test_abbreviated_long_options_refused(self):
        for args in [("--st", "n8"), ("--s", "n8"),
                     ("--q", "65617"), ("--q1", "65617")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
