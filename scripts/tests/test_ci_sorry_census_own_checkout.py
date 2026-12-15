"""ci-sorry-census.sh must scan its own checkout, not the caller's.

The script resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
scanned that checkout's ``ArkLib/`` with that checkout's
``lean_lexer.py`` and wrote ``--json`` there: a clean foreign tree
reported 0 holes and exited 0 while this checkout's live
``sorry``/``admit`` tokens were never scanned -- the same
wrong-checkout trap ``scripts/pg-warm.sh`` already resolves its own
directory to avoid.

This checkout holds one live ``sorry``; the other checkout is clean.
A run that chooses the other tree exits 0 and writes an empty census
there, while a run that chooses this tree exits 1, names the hole, and
writes the census here.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
GIT = shutil.which("git")
SCRIPTS = Path(__file__).resolve().parents[1]


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class CiSorryCensusOwnCheckout(unittest.TestCase):
    def make_tree(self, root, source):
        (root / "scripts").mkdir(parents=True)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Hole.lean").write_text(source, encoding="utf-8")
        subprocess.run([GIT, "init", "-q", str(root)], check=True)
        return root / "scripts"

    def make_trees(self, root):
        """This checkout (one live sorry) beside a clean checkout."""
        scripts = self.make_tree(
            root / "repo", "theorem hole : False := by sorry\n")
        shutil.copyfile(SCRIPTS / "ci-sorry-census.sh",
                        scripts / "ci-sorry-census.sh")
        other = root / "other"
        other_scripts = self.make_tree(
            other, "theorem ok : True := trivial\n")
        # A real second checkout carries its own lexer, which is what
        # let the old root resolution scan it cleanly and exit 0.
        for target in (scripts, other_scripts):
            shutil.copyfile(SCRIPTS / "lean_lexer.py",
                            target / "lean_lexer.py")
        env = {**os.environ, "TMPDIR": str(root)}
        return scripts, other, env

    def run_census(self, script, cwd, env):
        return subprocess.run(
            [BASH, str(script), "--json", "census.json"],
            cwd=cwd,
            env=env,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )

    def assert_own_checkout_scanned(self, root, other, result):
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Hole.lean:1:sorry", result.stdout)
        census = json.loads(
            (root / "repo" / "census.json").read_text(encoding="utf-8"))
        self.assertEqual(
            census,
            [{"file": "ArkLib/Hole.lean", "line": 1, "token": "sorry"}],
        )
        self.assertFalse((other / "census.json").exists())

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            result = self.run_census(
                scripts / "ci-sorry-census.sh", other, env)
            self.assert_own_checkout_scanned(root, other, result)

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            link = other / "scripts" / "ci-sorry-census.sh"
            link.symlink_to(scripts / "ci-sorry-census.sh")
            result = self.run_census(link, other, env)
            self.assert_own_checkout_scanned(root, other, result)


if __name__ == "__main__":
    unittest.main()
