"""ci-sorry-census.sh must scan its own checkout, not the caller's.

The census resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
scanned that tree's ``ArkLib/`` -- reporting that tree's holes (or its
clean bill) for this one, the same wrong-checkout trap
``scripts/pg-warm.sh`` already resolves its own directory to avoid.

This checkout's ``ArkLib/`` is clean and the other checkout's carries a
live ``sorry``, so a census of the wrong tree fails where a census of
this tree passes. Each tree gets a minimal ``lean_lexer`` stub exposing
exactly the surface the census calls (``explore``/``live_mask`` and the
identifier-boundary patterns), with every character live.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "ci-sorry-census.sh"
LEXER_STUB = (
    "ID_START = r'(?<![A-Za-z0-9_])'\n"
    "ID_END = r'(?![A-Za-z0-9_\\'])'\n"
    "def explore(text):\n"
    "    return [len(text)], False\n"
    "def live_mask(readings):\n"
    "    return bytes([1]) * readings[0]\n"
)


@unittest.skipIf(BASH is None, "bash is required")
class CiSorryCensusOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        trees = {}
        for name, body in (("repo", "theorem clean : True := trivial\n"),
                           ("other", "theorem hole : True := by sorry\n")):
            tree = root / name
            (tree / "scripts").mkdir(parents=True)
            (tree / "ArkLib").mkdir()
            (tree / "scripts" / "lean_lexer.py").write_text(
                LEXER_STUB, encoding="utf-8")
            (tree / "ArkLib" / "Clean.lean").write_text(
                body, encoding="utf-8")
            trees[name] = tree
        shutil.copyfile(SCRIPT, trees["repo"] / "scripts" / "ci-sorry-census.sh")
        subprocess.run(["git", "init", "-q", str(trees["other"])],
                       check=True)
        return trees["repo"], trees["other"]

    def run_census(self, script, cwd):
        return subprocess.run(
            [BASH, str(script)], cwd=cwd, env=dict(os.environ),
            capture_output=True, text=True, check=False,
        )

    def assert_own_tree_scanned(self, result):
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)
        self.assertIn("0 live holes", result.stdout)

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            self.assert_own_tree_scanned(self.run_census(
                repo / "scripts" / "ci-sorry-census.sh", other))

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            link = other / "scripts" / "ci-sorry-census.sh"
            link.symlink_to(repo / "scripts" / "ci-sorry-census.sh")
            self.assert_own_tree_scanned(self.run_census(link, other))


if __name__ == "__main__":
    unittest.main()
