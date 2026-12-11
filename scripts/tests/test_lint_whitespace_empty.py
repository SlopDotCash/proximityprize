"""Empty Lean files in scripts/lintWhitespace.sh.

The check treats an empty file as clean (its final-newline test is guarded
by ``[ -s "$file" ]``), but the ``-i`` fixer appended a newline to it
anyway: running the fixer on a clean tree produced a diff. The fixer must
only change what the check flags, while still terminating a non-empty
file that lacks a final newline.
"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceEmptyFile(unittest.TestCase):
    def test_fix_leaves_empty_file_empty(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            script = root / "scripts" / "lintWhitespace.sh"
            shutil.copyfile(SCRIPT, script)
            empty = root / "ArkLib" / "Empty.lean"
            empty.write_bytes(b"")
            unterminated = root / "ArkLib" / "Unterminated.lean"
            unterminated.write_bytes(b"theorem ok : True := trivial")

            fix = subprocess.run([BASH, str(script), "-i"], cwd=root,
                                 capture_output=True, text=True)
            self.assertEqual(fix.returncode, 0, fix.stdout + fix.stderr)
            self.assertEqual(empty.read_bytes(), b"")
            self.assertEqual(unterminated.read_bytes(),
                             b"theorem ok : True := trivial\n")


if __name__ == "__main__":
    unittest.main()
