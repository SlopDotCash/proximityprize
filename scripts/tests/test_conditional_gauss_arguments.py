"""Argument validation for the conditional Gauss estimate probe.

A typo such as ``nolambd`` was ignored and the lambda-term estimate ran
instead of the requested lambda-free estimate, exiting 0.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/conditional_gauss.py"


class ConditionalGaussArguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("nolambd",), ("nolambda", "extra"), ("extra",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("usage: conditional_gauss.py [nolambda]", result.stderr)
                self.assertNotIn("dominant p=0 row", result.stdout)


if __name__ == "__main__":
    unittest.main()
