import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
BASH = shutil.which("bash")
GIT = shutil.which("git")


@unittest.skipIf(BASH is None or GIT is None or not hasattr(os, "mkfifo"),
                 "bash, git and mkfifo are required")
class CiSorryCensusNonRegularTests(unittest.TestCase):
    def run_census(self, setup):
        with tempfile.TemporaryDirectory(prefix="ci-sorry-census-test-") as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            for name in ("ci-sorry-census.sh", "lean_lexer.py"):
                shutil.copyfile(SCRIPTS / name, root / "scripts" / name)
            (root / "ArkLib" / "Ok.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8")
            setup(root)
            subprocess.run([GIT, "init", "-q", "."], cwd=root, check=True)
            return subprocess.run(
                [BASH, "scripts/ci-sorry-census.sh"], cwd=root,
                capture_output=True, encoding="utf-8", errors="replace",
                env={**os.environ, "TMPDIR": tmp}, timeout=20)

    def test_fifo_named_lean_does_not_block_the_census(self):
        result = self.run_census(
            lambda root: os.mkfifo(root / "ArkLib" / "Pipe.lean"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("0 live holes", result.stdout)

    def test_directory_named_lean_is_not_scanned_as_a_file(self):
        def setup(root):
            inner = root / "ArkLib" / "Dir.lean"
            inner.mkdir()
            (inner / "Inner.lean").write_text(
                "theorem hidden : False := by sorry\n", encoding="utf-8")
        result = self.run_census(setup)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Dir.lean/Inner.lean:1:sorry", result.stdout)


if __name__ == "__main__":
    unittest.main()
