"""The layout checker must not pass over zero tracked files.

Run against a tree with no tracked files (a fresh ``git init``, or the
script copied outside the repository), ``git ls-files`` is empty and
the checker printed "Repository layout passed" having classified
nothing; outside a repository at all it crashed with a
CalledProcessError traceback.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-layout.py"


class VacuousLayoutTests(unittest.TestCase):
    def run_checker(self, root):
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SCRIPT, scripts / "check-layout.py")
        return subprocess.run(
            [sys.executable, str(scripts / "check-layout.py")],
            capture_output=True, text=True)

    def test_empty_repository_fails_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            result = self.run_checker(root)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("passed", result.stdout)

    def test_outside_a_repository_fails_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_checker(Path(directory))
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
