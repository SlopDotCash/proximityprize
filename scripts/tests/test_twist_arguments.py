"""twist argument validation.

Out-of-domain arguments certified nothing or worse: n = 0 scanned no alphas
and printed 0, a non-power-of-two n is outside the n = 2^nu labelling
domain, m < 0 reported alphas with tot = 0 as violations, a labelling longer
than n had extra positions silently ignored (shorter crashed), and
characters outside ACB. were silently treated as unused.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fewhead_circle_walk/twist.py"


class TwistArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("0", "1", ""), ("3", "1", "AAA"), ("1", "1", "A"),
                     ("4", "0", "A..."), ("4", "-1", "A..."),
                     ("2", "1", "AAAA"), ("4", "1", "A"),
                     ("4", "1", "AXXX"), ("4", "1"), ("4", "1", "A...", "extra")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_valid_labelling_still_scans(self):
        result = self.run_probe("4", "1", "A...")
        self.assertEqual(result.returncode, 0)
        self.assertTrue(result.stdout.startswith("0 "))

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
