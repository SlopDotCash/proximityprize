"""Argument validation for the emit-window probe.

A zero rate or hdiv crashed with a bare ZeroDivisionError, a negative rate
with a bare TypeError (j_bound returns None), a negative error count with a
bare ZeroDivisionError (H = 0), and a negative --pmax with a bare ValueError
(max() of an empty sequence in check_window) — all after argparse had
already accepted the arguments.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/emit_window.py"


class EmitWindowArguments(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        for args in [("0", "310285000", "256", "X"),
                     ("-1", "310285000", "256", "X"),
                     ("2", "-1", "256", "X"),
                     ("2", "310285000", "0", "X"),
                     ("2", "310285000", "256", "X", "--pmax", "-1")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertNotIn("# Python (final_windows.py)", result.stdout)


if __name__ == "__main__":
    unittest.main()
