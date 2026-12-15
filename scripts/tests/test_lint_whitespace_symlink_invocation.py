"""Symlink invocation must check this checkout, not the link's tree.

`scripts/lintWhitespace.sh` resolves the repository root from
`dirname "${BASH_SOURCE[0]}"`. Invoked through a symlink placed in
another checkout's `scripts/` directory, that is the other checkout:
the check scanned its (clean) `ArkLib/` and reported success while
this checkout's trailing whitespace went unseen -- and with `-i` it
rewrote the other tree's files. A symlinked `scripts` directory has
the same trap through bash's logical `cd ..`. `pg-warm.sh` already
resolves its own checkout the same way this test requires here.
"""

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceSymlinkInvocation(unittest.TestCase):
    def make_trees(self, root):
        """This checkout (trailing whitespace) beside a clean other tree."""
        scripts = root / "repo" / "scripts"
        ark_lib = root / "repo" / "ArkLib"
        scripts.mkdir(parents=True)
        ark_lib.mkdir()
        shutil.copyfile(SCRIPT, scripts / "lintWhitespace.sh")
        bad = ark_lib / "Bad.lean"
        bad.write_text("theorem bad : True := trivial \n", encoding="utf-8")
        other_scripts = root / "other" / "scripts"
        other_ark_lib = root / "other" / "ArkLib"
        other_scripts.mkdir(parents=True)
        other_ark_lib.mkdir()
        clean = other_ark_lib / "Clean.lean"
        clean.write_text("theorem clean : True := trivial\n", encoding="utf-8")
        elsewhere = root / "elsewhere"
        elsewhere.mkdir()
        return scripts, bad, other_scripts, clean, elsewhere

    def run_script(self, script, elsewhere, *args):
        return subprocess.run(
            [BASH, str(script), *args],
            cwd=elsewhere,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_symlinked_script_checks_its_own_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, _bad, other_scripts, _clean, elsewhere = \
                self.make_trees(root)
            link = other_scripts / "lintWhitespace.sh"
            link.symlink_to(scripts / "lintWhitespace.sh")
            result = self.run_script(link, elsewhere)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("Trailing whitespace", result.stdout)

    def test_symlinked_scripts_directory_fixes_its_own_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, bad, _other_scripts, clean, elsewhere = \
                self.make_trees(root)
            (root / "other" / "scripts-link").symlink_to(
                scripts, target_is_directory=True)
            result = self.run_script(
                root / "other" / "scripts-link" / "lintWhitespace.sh",
                elsewhere, "-i")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(
                bad.read_text(encoding="utf-8"),
                "theorem bad : True := trivial\n",
            )
            self.assertEqual(
                clean.read_text(encoding="utf-8"),
                "theorem clean : True := trivial\n",
            )


if __name__ == "__main__":
    unittest.main()
