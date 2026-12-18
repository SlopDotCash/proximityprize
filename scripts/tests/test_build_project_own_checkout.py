"""build-project.sh must build its own checkout, not the caller's.

The script resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
ran that tree's ``lake-locked.sh build`` and reported that tree's result
for this one -- the same wrong-checkout trap ``scripts/pg-warm.sh``
already resolves its own directory to avoid.

Each tree gets a stub ``lake-locked.sh`` that prints its working
directory, so the printed directory is the checkout the script chose
to build.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "build-project.sh"


@unittest.skipIf(BASH is None, "bash is required")
class BuildProjectOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        """This checkout beside another git checkout, each with a stub."""
        trees = {}
        for name in ("repo", "other"):
            tree = root / name
            (tree / "scripts").mkdir(parents=True)
            stub = tree / "scripts" / "lake-locked.sh"
            stub.write_text(
                "#!/usr/bin/env bash\n"
                f"echo {name}:$(pwd -P)\n",
                encoding="utf-8",
            )
            stub.chmod(0o755)
            trees[name] = tree
        shutil.copyfile(SCRIPT, trees["repo"] / "scripts" / "build-project.sh")
        subprocess.run(["git", "init", "-q", str(trees["other"])],
                       check=True)
        return trees["repo"], trees["other"]

    def run_build(self, script, cwd):
        return subprocess.run(
            [BASH, str(script)], cwd=cwd, env=dict(os.environ),
            capture_output=True, text=True, check=False,
        )

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            result = self.run_build(
                repo / "scripts" / "build-project.sh", other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn(f"repo:{repo}", result.stdout.splitlines())
            self.assertNotIn(f"other:{other}", result.stdout.splitlines())

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            link = other / "scripts" / "build-project.sh"
            link.symlink_to(repo / "scripts" / "build-project.sh")
            result = self.run_build(link, other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn(f"repo:{repo}", result.stdout.splitlines())
            self.assertNotIn(f"other:{other}", result.stdout.splitlines())


if __name__ == "__main__":
    unittest.main()
