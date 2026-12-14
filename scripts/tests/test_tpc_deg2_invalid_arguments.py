"""Refuse invalid arguments to the tpc deg2 probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_point_counting/tpc_deg2.py"


class TestTpcDeg2InvalidArguments(unittest.TestCase):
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
        for args in [('8', '17', '7'), ('8', '1'), ('x',), ('8', 'x'), ('8', '17', 'x'), (), ('12',), ('6',), ('20',), ('9',), ('0',), ('-8',)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
