"""lintWhitespace.sh invoked through a symlink checks its own checkout.

The script cd'ed to `dirname "$0"/..`, so a symlink placed in another
tree made it scan that tree's ArkLib/ (or report it missing) instead of
the checkout the real script lives in. The bad file here is only in the
real checkout; the link lives elsewhere.
"""
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceSymlinkedScript(unittest.TestCase):
    def test_symlinked_script_scans_its_own_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "repo"
            (repo / "scripts").mkdir(parents=True)
            (repo / "ArkLib").mkdir()
            shutil.copyfile(SCRIPT, repo / "scripts" / "lintWhitespace.sh")
            (repo / "ArkLib" / "Bad.lean").write_text(
                "theorem bad : True := trivial \n", encoding="utf-8")
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            link = elsewhere / "lintWhitespace.sh"
            try:
                link.symlink_to(
                    os.path.relpath(repo / "scripts" / "lintWhitespace.sh",
                                    elsewhere))
            except OSError:
                self.skipTest("symlinks unavailable")
            result = subprocess.run(
                [BASH, str(link)], cwd=elsewhere,
                capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("Trailing whitespace", result.stdout)
            self.assertIn("Bad.lean", result.stdout)


if __name__ == "__main__":
    unittest.main()
