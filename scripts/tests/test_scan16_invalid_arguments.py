"""Refuse invalid arguments to the transfer norms scan16 probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_norms/scan16.py"


class TestScan16InvalidArguments(unittest.TestCase):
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
        for args in [('x', '6000', '2,3', 'out.json'), ('33', 'x', '2,3', 'out.json'), ('33', '6000', '2,x', 'out.json'), (), ('100', '200', '6', 'out.json'), ('100', '200', '2,6', 'out.json'), ('100', '200', '0', 'out.json'), ('100', '200', '-2', 'out.json'), ('100', '200', '2,2', 'out.json')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
