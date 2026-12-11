"""CRLF trailing whitespace in scripts/lintWhitespace.sh.

A Windows-line-ending file whose lines end in spaces before the CR was
reported clean by the check, and the `-i` fixer left the spaces in place:
both patterns anchored the blanks directly before the LF.
"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceCrlf(unittest.TestCase):
    def test_crlf_trailing_whitespace_is_reported_and_fixed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            script = root / "scripts" / "lintWhitespace.sh"
            shutil.copyfile(SCRIPT, script)
            bad = root / "ArkLib" / "Bad.lean"
            bad.write_bytes(b"theorem bad : True := trivial \r\n"
                            b"theorem ok : True := trivial\r\n")

            check = subprocess.run([BASH, str(script)], cwd=root,
                                   capture_output=True, text=True)
            self.assertEqual(check.returncode, 1, check.stdout + check.stderr)
            self.assertIn("Trailing whitespace", check.stdout)

            fix = subprocess.run([BASH, str(script), "-i"], cwd=root,
                                 capture_output=True, text=True)
            self.assertEqual(fix.returncode, 0, fix.stdout + fix.stderr)
            self.assertEqual(bad.read_bytes(),
                             b"theorem bad : True := trivial\r\n"
                             b"theorem ok : True := trivial\r\n")

            recheck = subprocess.run([BASH, str(script)], cwd=root,
                                     capture_output=True, text=True)
            self.assertEqual(recheck.returncode, 0, recheck.stdout + recheck.stderr)


if __name__ == "__main__":
    unittest.main()
