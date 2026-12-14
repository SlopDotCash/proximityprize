"""Refuse invalid arguments to the sponsor fo mca big probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_regime/fo_mca_big.py"


class TestFoMcaBigInvalidArguments(unittest.TestCase):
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
        for args in [('x', '2', '10'), ('7', '0', '10'), ('7', '-2', '10'),
                     ('7', '2', 'x'), ('7', '2', ''), ('7', '2', '0'),
                     ('7', '2', '-5'), ('-1', '2', '10'), ('99999', '2', '10'),
                     ('9' * 5000, '2', '10'), ('7', '2'), (),
                     ('7', '2', '10', 'extra'), ('7', '2147483648', '10'),
                     ('0', '2', '10')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
