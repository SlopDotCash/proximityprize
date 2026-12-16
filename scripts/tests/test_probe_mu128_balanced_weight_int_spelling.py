"""Regression tests: integer options read plain decimal digits only."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu128_balanced_weight.py"


class Mu128BalancedWeightIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        # The probe's sibling imports need python-flint, which argument
        # parsing must not depend on; stub it so argparse is reached.
        with tempfile.TemporaryDirectory() as stub:
            Path(stub, "flint.py").write_text("fmpz_mat = object\n")
            env = dict(os.environ, PYTHONPATH=stub)
            return subprocess.run(
                [sys.executable, str(PROBE), *args],
                capture_output=True, text=True, timeout=60,
                cwd=PROBE.parent, env=env,
            )

    def test_non_plain_spellings_are_refused(self):
        for args in (("--field", "+1"), ("--field", "١"),
                     ("--shifts", "1_0"), ("--shifts", " 1")):
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--field", "3")
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("invalid choice", result.stderr)


if __name__ == "__main__":
    unittest.main()
