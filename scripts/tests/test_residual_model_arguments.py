"""Argument validation for the residual_model p2 written-floors probe.

residual_model takes no arguments: run as a script it evaluates a fixed
table of shapes. A stray argument (``--help``, a mistyped flag, a leftover
value from a sibling probe) was silently ignored, so the full evaluation
ran and exited 0 as if the argument had been honoured. Importing it as a
library (as test_nomin does) must keep working whatever sys.argv holds.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE_DIR = ROOT / "scripts/probes/p2_written_floors"
PROBE = PROBE_DIR / "residual_model.py"


class ResidualModelArgumentTests(unittest.TestCase):
    def test_stray_arguments_refused(self):
        for args in [("--help",), ("extra",), ("2", "309950000")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("usage: residual_model.py", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_import_as_library_ignores_argv(self):
        code = (
            "import sys; sys.path.insert(0, sys.argv[1]); "
            "sys.argv = ['residual_model.py', '--help']; "
            "import residual_model; print(residual_model.N)"
        )
        result = subprocess.run(
            [sys.executable, "-c", code, str(PROBE_DIR)],
            capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(str(1 << 30), result.stdout)


if __name__ == "__main__":
    unittest.main()
