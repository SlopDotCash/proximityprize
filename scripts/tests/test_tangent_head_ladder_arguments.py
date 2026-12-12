"""Argument validation for the tangent head ladder probe.

Accepted forms: no arguments (standard rows) or --deep (also the larger
DEEP_ROWS shapes).  An unknown argument such as the typo --dep was
silently ignored and only the standard rows were certified, so the
output read as a completed deep run that never checked the deep rows.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_tangent_head_ladder.py"


class TangentHeadLadderArguments(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [("--dep",), ("--bogus",), ("--deep", "--bogus")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("safe through", result.stdout)


if __name__ == "__main__":
    unittest.main()
