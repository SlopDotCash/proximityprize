"""A vacuous scripts/lintWhitespace.sh run.

An ArkLib with no .lean files at all (a sparse or wrong tree, a library
emptied of sources) used to pass the whitespace check: the file list was
empty, so nothing was examined and nothing was flagged. That is the same
vacuous pass check-layout.py and check-research-boundary.py already refuse
for zero tracked files / zero production sources. The check (and the -i
fixer, which shares the listing) must fail instead, while a tree with a
clean Lean file still passes.
"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceVacuous(unittest.TestCase):
    def run_script(self, root: Path, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run([BASH, str(root / "scripts" / "lintWhitespace.sh"), *args],
                              cwd=root, capture_output=True, text=True)

    def tree(self, tmp: str) -> Path:
        root = Path(tmp)
        (root / "scripts").mkdir()
        (root / "ArkLib").mkdir()
        shutil.copyfile(SCRIPT, root / "scripts" / "lintWhitespace.sh")
        return root

    def test_no_lean_sources_fails_instead_of_passing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.tree(tmp)
            check = self.run_script(root)
            self.assertNotEqual(check.returncode, 0, check.stdout + check.stderr)
            fix = self.run_script(root, "-i")
            self.assertNotEqual(fix.returncode, 0, fix.stdout + fix.stderr)

    def test_a_clean_lean_file_still_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.tree(tmp)
            (root / "ArkLib" / "Clean.lean").write_bytes(b"theorem ok : True := trivial\n")
            check = self.run_script(root)
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)


if __name__ == "__main__":
    unittest.main()
