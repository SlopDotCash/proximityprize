"""update-lib.sh must regenerate its own checkout, not the caller's.

The script resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
ran that tree's ``scripts/update-library-surfaces.py``, rewriting that
tree's library surfaces and reporting success while this checkout's
umbrella stayed stale -- the same wrong-checkout trap
``scripts/pg-warm.sh`` already resolves its own directory to avoid.

Each tree here carries a stub ``update-library-surfaces.py`` that prints
its working directory, so the printed directory is the checkout the
script chose to regenerate.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "update-lib.sh"
STUB = "import os\nprint(os.path.realpath(os.getcwd()))\n"


@unittest.skipIf(BASH is None, "bash is required")
class UpdateLibOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        """This checkout beside another git checkout, each with a stub."""
        scripts = root / "repo" / "scripts"
        scripts.mkdir(parents=True)
        shutil.copyfile(SCRIPT, scripts / "update-lib.sh")
        (scripts / "update-library-surfaces.py").write_text(
            STUB, encoding="utf-8")
        other = root / "other"
        (other / "scripts").mkdir(parents=True)
        (other / "scripts" / "update-library-surfaces.py").write_text(
            STUB, encoding="utf-8")
        subprocess.run(["git", "init", "-q", str(other)], check=True)
        return scripts, other

    def run_update(self, script, cwd):
        return subprocess.run(
            [BASH, str(script)],
            cwd=cwd,
            env=os.environ,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other = self.make_trees(root)
            result = self.run_update(scripts / "update-lib.sh", other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(result.stdout.splitlines(), [str(root / "repo")])

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other = self.make_trees(root)
            link = other / "scripts" / "update-lib.sh"
            link.symlink_to(scripts / "update-lib.sh")
            result = self.run_update(link, other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(result.stdout.splitlines(), [str(root / "repo")])


if __name__ == "__main__":
    unittest.main()
