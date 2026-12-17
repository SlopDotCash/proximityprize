"""Refuse invalid arguments to the order2 search probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order2_search.py"


class TestOrder2SearchInvalidArguments(unittest.TestCase):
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
        for args in [('2', 'bls', 'typo', '10'), ('2', 'bls', 'common', '10', '0', '1e308'), ('x', 'bls', 'common', '10'), ('3', 'bls', 'common', '10'), ('2', 'bogus', 'common', '10'), ('2', 'bls', 'common', 'x'), ('2', 'bls', 'common', '10', 'x'), ('2', 'bls', 'common', '10', '0.3', 'x'), (), ('2', 'bls', 'common', '0'), ('2', 'bls', 'common', '-1'), ('2', 'bls', 'common', '1'), ('2', 'bls', 'common', '10', '0.9', '0.1'), ('2', 'bls', 'common', '10', 'nan', '0.6')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
