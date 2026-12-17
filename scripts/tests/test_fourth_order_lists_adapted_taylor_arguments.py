"""Argument validation for the fourth-order adapted Taylor probe.

A bogus integer tracebacked in int(), and an unknown budget,
unsupported rate or impossible m/W/v/c tracebacked as a
ValueError from verify_profile/rank_bound, after the command
line had already printed."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/adapted_taylor.py"


class AdaptedTaylorArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('bogus', '2', '111', '62', '149', '14'), ('127', '2', '111', '62', '149', '14'), ('bls', '3', '111', '62', '149', '14'), ('bls', '2', '0', '62', '149', '14'), ('bls', '2', '111', '-1', '149', '14'), ('bls', 'x', '111', '62', '149', '14'), ('bls', '2', '111', '62', '149'), ('bls', '2', '111', '62', '149', '14', '0'), ('bls', '2', '111', '62', '149', '14', '1'), ('bls', '2', '111', '62', '149', '14', '1073741825'), ('128', '2', '111', '62', '149', '14'), ('4097', '2', '111', '62', '149', '14'), ('9' * 5000, '2', '111', '62', '149', '14')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
