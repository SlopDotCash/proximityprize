"""Argument validation for the axiomize debug helper.

DST equal to SRC overwrote the tracked source with its scratch copy,
a reversed LO/HI window axiomised every declaration, and extra
arguments were silently dropped.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/axiomize.py"


class AxiomizeArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    SOURCE = "theorem a : True := by\n  trivial\ntheorem b : True := by\n  trivial\n"

    def test_hardlinked_output_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "src.lean"
            dst = Path(directory) / "dst.lean"
            text = "import Mathlib\ntheorem a : True := by trivial\n"
            src.write_text(text)
            dst.hardlink_to(src)
            self.assert_refused(str(src), str(dst), "1", "2")
            self.assertEqual(src.read_text(), text)

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "A.lean"
            src.write_text(self.SOURCE, encoding="utf-8")
            dst = Path(directory) / "B.lean"
            for args in [(str(src), str(src), "1", "2"),
                         (str(src), str(dst), "5", "2"),
                         (str(src), str(dst), "0", "2"),
                         (str(src), str(dst), "1", "2", "EXTRA"),
                         (str(Path(directory) / "missing.lean"), str(dst), "1", "2")]:
                with self.subTest(args=args):
                    self.assert_refused(*args)
            self.assertEqual(src.read_text(encoding="utf-8"), self.SOURCE)

    def test_valid_copy_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "A.lean"
            src.write_text(self.SOURCE, encoding="utf-8")
            dst = Path(directory) / "B.lean"
            result = self.run_probe(str(src), str(dst), "1", "2")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("axiom b : True", dst.read_text(encoding="utf-8"))



if __name__ == "__main__":
    unittest.main()
