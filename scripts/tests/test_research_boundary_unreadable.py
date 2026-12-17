"""An unreadable production source is reported, not a traceback.

A production ``.lean`` file that is not valid UTF-8 (or cannot be
read) crashed the boundary checker with a ``UnicodeDecodeError``
traceback, so no other production file was audited and the report
named neither the file nor any research import after it. The file
must be named as a failure and the rest of the tree still checked.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class UnreadableSourceTests(unittest.TestCase):
    def run_checker(self, root):
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        for name in ("check-research-boundary.py", "lean_lexer.py"):
            shutil.copyfile(SCRIPTS / name, scripts / name)
        return subprocess.run(
            [sys.executable, str(scripts / "check-research-boundary.py")],
            capture_output=True, text=True)

    def test_non_utf8_source_is_named_and_rest_is_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            library = root / "ArkLib"
            library.mkdir()
            (library / "Bad.lean").write_bytes(b"def x := \xff\n")
            (library / "Client.lean").write_text(
                "import ArkLib.Research.Secret\n", encoding="utf-8")
            result = self.run_checker(root)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("ArkLib/Bad.lean", result.stdout)
            self.assertIn("unreadable", result.stdout)
            self.assertIn("ArkLib/Client.lean:1: forbidden import "
                          "ArkLib.Research.Secret", result.stdout)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
