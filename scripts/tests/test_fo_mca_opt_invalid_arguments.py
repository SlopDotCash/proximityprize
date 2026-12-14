"""Refuse invalid arguments to the sponsor fo mca opt probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sponsor_regime/fo_mca_opt.py"


class TestFoMcaOptInvalidArguments(unittest.TestCase):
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
        for args in [('1024',) + ('1:2:1',) * 4, ('x', '1:2:1', '1:2:1', '1:2:1', '1:2:1'), ('7', 'x', '1:2:1', '1:2:1', '1:2:1'), ('7', '1:2', '1:2:1', '1:2:1', '1:2:1'), ('7', '1:2:1', '1:2:1', '1:2:1', '1:2:1', 'extra'), (), ('7', '5:2:1', '1:2:1', '1:2:1', '1:2:1'), ('7', '1:2:-1', '1:2:1', '1:2:1', '1:2:1'), ('7', '1:2:1', '5:2:1', '1:2:1', '1:2:1'), ('7', '0:2:1', '1:2:1', '1:2:1', '1:2:1')]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
