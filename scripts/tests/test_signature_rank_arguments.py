"""signature_rank argument validation.

nu_max < 4 printed no rows and exited 0; extra arguments were silently ignored.
Validation runs before any solver import, so these cases need no pysat.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fewhead_circle_walk/signature_rank.py"


class SignatureRankArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("3",), ("0",), ("-1",), ("4", "extra")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_small_valid_run(self):
        result = self.run_probe("4")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("n=16:", result.stdout)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
