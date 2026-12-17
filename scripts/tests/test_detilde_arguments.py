"""Argument validation for the combining-tilde renamer.

Extra arguments were silently ignored while the file was rewritten in place, and a missing file tracebacked."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/detilde.py"


class DetildeArguments(unittest.TestCase):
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
            src = Path(d) / "t.lean"
            src.write_text("def x\u0303 := 1\n", encoding="utf-8")
            self.assert_refused(str(src), "extra", cwd=d)
            self.assertIn("x\u0303", src.read_text(encoding="utf-8"))
            self.assert_refused(str(Path(d) / "missing.lean"), cwd=d)
            self.assert_refused(cwd=d)

    def test_aliases_refused_without_modification(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / "A.lean"
            source.write_text("def x\u0303 := 1\n", encoding="utf-8")
            alias = Path(d) / "alias.lean"
            alias.symlink_to(source)
            self.assert_refused(str(alias), cwd=d)
            alias.unlink()
            alias.hardlink_to(source)
            self.assert_refused(str(alias), cwd=d)
            self.assertIn("x\u0303", source.read_text(encoding="utf-8"))

    def test_valid_rename_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / "t.lean"
            src.write_text("def x\u0303 := 1 -- x\u0303 in comment\n", encoding="utf-8")
            result = self.run_probe(str(src), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            text = src.read_text(encoding="utf-8")
            self.assertIn("def xtl", text)
            self.assertIn("-- x\u0303 in comment", text)


if __name__ == "__main__":
    unittest.main()
