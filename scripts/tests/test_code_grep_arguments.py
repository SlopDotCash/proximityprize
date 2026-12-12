"""Argument validation for the Lean code grep.

An empty file list exited 0 with no hits (a clean-looking audit of nothing), and missing arguments or a listed-but-absent file tracebacked."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/code_grep.py"


class CodeGrepArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            empty = Path(d) / "empty.txt"; empty.write_text("", encoding="utf-8")
            listed = Path(d) / "list.txt"; listed.write_text("missing.lean\n", encoding="utf-8")
            self.assert_refused("sorry", cwd=d)
            self.assert_refused("sorry", str(empty), cwd=d)
            self.assert_refused("sorry", str(listed), cwd=d)
            self.assert_refused("[", str(listed), cwd=d)

    def test_malformed_text_and_live_code(self):
        with tempfile.TemporaryDirectory() as d:
            listed = Path(d) / "list.txt"
            listed.write_bytes(b"\xff")
            self.assert_refused("sorry", str(listed), cwd=d)
            listed.write_text("A.lean\n", encoding="utf-8")
            source = Path(d) / "A.lean"
            source.write_bytes(b"\xff")
            self.assert_refused("sorry", str(listed), cwd=d)
            source.write_text('def text := "sorry"\n/- sorry -/\ntheorem t : True := by sorry\n')
            result = self.run_probe("sorry", str(listed), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), ["A.lean:3: theorem t : True := by sorry"])

    def test_valid_grep_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / "A.lean"; src.write_text("theorem a := by sorry\n", encoding="utf-8")
            listed = Path(d) / "list.txt"; listed.write_text(str(src) + "\n", encoding="utf-8")
            result = self.run_probe("sorry", str(listed), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("sorry", result.stdout)


if __name__ == "__main__":
    unittest.main()
