"""Refuse invalid arguments to the cubic extended leaves probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/extended_leaves.py"


class TestExtendedLeavesInvalidArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [('x', '3', '0'), ('8', 'x', '0'), ('8', '3', 'x'), ('8', '3', '0', 'x'), (), ('8', '3'), ('8', '3', '0', '1', 'extra'), ('6', '3', '5'), ('12', '3', '5'), ('0', '3', '5'), ('-8', '3', '5'), ('2', '3', '5')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
