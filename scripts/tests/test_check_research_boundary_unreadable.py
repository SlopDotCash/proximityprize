"""An unreadable production source is named, not a traceback."""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


class UnreadableSourceTests(unittest.TestCase):
    def run_checker(self, root):
        scripts = root / "scripts"
        scripts.mkdir()
        for name in ("check-research-boundary.py", "lean_lexer.py"):
            shutil.copy(SCRIPTS / name, scripts / name)
        return subprocess.run(
            [sys.executable, str(scripts / "check-research-boundary.py")],
            capture_output=True, text=True)

    def test_non_utf8_source_is_named_and_others_still_checked(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            library = root / "ArkLib"
            library.mkdir()
            (library / "Bad.lean").write_bytes(b"def x := \xff\n")
            (library / "Foo.lean").write_text(
                "import ArkLib.Research.Foo\n", encoding="utf-8")
            result = self.run_checker(root)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 1, output)
            self.assertIn("ArkLib/Bad.lean", output)
            self.assertIn("forbidden import ArkLib.Research.Foo", output)
            self.assertNotIn("Traceback", output)

    def test_clean_source_still_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            library = root / "ArkLib"
            library.mkdir()
            (library / "Foo.lean").write_text(
                "import ArkLib.Data.Foo\n", encoding="utf-8")
            result = self.run_checker(root)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
