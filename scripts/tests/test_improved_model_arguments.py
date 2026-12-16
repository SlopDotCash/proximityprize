"""Argument validation for the improved two-surface model probe.

Missing arguments died with an IndexError traceback, ``--help`` with a
ValueError, a rate outside RHO (e.g. 3) with a KeyError deep in the
scan, and extra arguments were silently ignored while the expensive
shape search ran.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE_DIR = ROOT / "scripts/probes/p2_written_floors"
sys.path.insert(0, str(PROBE_DIR))
import improved_model


class ParseArgsTests(unittest.TestCase):
    def test_valid_forms(self):
        self.assertEqual(improved_model.parse_args(["2", "309950000"]),
                         (2, [309950000]))
        self.assertEqual(improved_model.parse_args(["4", "529650000,529660000"]),
                         (4, [529650000, 529660000]))

    def test_refused_forms(self):
        for argv in (
            [], ["2"], ["2", "309950000", "extra"], ["--help"],
            ["3", "309950000"], ["0", "309950000"], ["02", "309950000"],
            ["2", ""], ["2", "309950000,"], ["2", ",309950000"],
            ["2", "309_950_000"], ["2", "+309950000"], ["2", "0309950000"],
            ["2", "0"], ["2", "-1"], ["2", str(improved_model.N)],
            ["2", "309950000,309950000"], ["2", "9" * 5000],
        ):
            with self.subTest(argv=argv):
                self.assertIsNone(improved_model.parse_args(argv))


class CommandLineTests(unittest.TestCase):
    def test_unknown_arguments_refused(self):
        for args in [(), ("--help",), ("3", "309950000"),
                     ("2", "309950000", "extra")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE_DIR / "improved_model.py"), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("usage: improved_model.py", result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()


class ImprovedModelAssertionsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/p2_written_floors/improved_model.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in ['2', '1']]
            result = subprocess.run(
                [sys.executable, *['-O'], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('assertions', result.stderr)


if __name__ == "__main__":
    unittest.main()
