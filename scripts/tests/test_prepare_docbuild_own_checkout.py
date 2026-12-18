"""prepare-docbuild.sh must prepare its own checkout, not the caller's.

The script changed directory to ``git rev-parse --show-toplevel`` in the
caller's cwd. Invoked by path (or through a symlink) while standing in
another checkout, it therefore created ``docbuild/`` in that tree,
copied that tree's ``references.bib`` into it and ran that tree's
``lake-locked.sh -d docbuild update`` -- preparing the wrong checkout
and reporting success, the same trap ``scripts/pg-warm.sh`` already
resolves its own directory to avoid.

Each tree gets a stub ``lake-locked.sh`` printing its working directory
and a distinct ``references.bib``, so both the printed directory and
the copied bibliography name the checkout that was prepared.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "prepare-docbuild.sh"


@unittest.skipIf(BASH is None, "bash is required")
class PrepareDocbuildOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        trees = {}
        for name in ("repo", "other"):
            tree = root / name
            (tree / "scripts").mkdir(parents=True)
            bib_dir = tree / "website" / "blueprint" / "src"
            bib_dir.mkdir(parents=True)
            (bib_dir / "references.bib").write_text(
                f"% {name} bibliography\n", encoding="utf-8")
            stub = tree / "scripts" / "lake-locked.sh"
            stub.write_text(
                "#!/usr/bin/env bash\n"
                f"echo {name}:$(pwd -P)\n",
                encoding="utf-8",
            )
            stub.chmod(0o755)
            trees[name] = tree
        shutil.copyfile(SCRIPT, trees["repo"] / "scripts" / "prepare-docbuild.sh")
        subprocess.run(["git", "init", "-q", str(trees["other"])],
                       check=True)
        return trees["repo"], trees["other"]

    def run_prepare(self, script, cwd):
        return subprocess.run(
            [BASH, str(script)], cwd=cwd, env=dict(os.environ),
            capture_output=True, text=True, check=False,
        )

    def assert_own_tree_prepared(self, result, repo, other):
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)
        self.assertIn(f"repo:{repo}", result.stdout.splitlines())
        self.assertNotIn(f"other:{other}", result.stdout.splitlines())
        copied = repo / "docbuild" / "docs" / "references.bib"
        self.assertEqual(copied.read_text(encoding="utf-8"),
                         "% repo bibliography\n")
        self.assertFalse((other / "docbuild").exists())

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            self.assert_own_tree_prepared(
                self.run_prepare(
                    repo / "scripts" / "prepare-docbuild.sh", other),
                repo, other)

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            link = other / "scripts" / "prepare-docbuild.sh"
            link.symlink_to(repo / "scripts" / "prepare-docbuild.sh")
            self.assert_own_tree_prepared(
                self.run_prepare(link, other), repo, other)


if __name__ == "__main__":
    unittest.main()
