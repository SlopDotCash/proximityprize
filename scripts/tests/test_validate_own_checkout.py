"""validate.sh must validate its own checkout, not the caller's.

The script resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
ran that tree's checks and reported that tree's result for this one --
the same wrong-checkout trap ``scripts/pg-warm.sh`` already resolves
its own directory to avoid.

The first check validate.sh runs is the Python regression suite via
``uv``; stubbing ``uv`` to print its working directory and fail stops
the script right there, so the printed directory is the checkout the
script chose to validate.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "validate.sh"


@unittest.skipIf(BASH is None, "bash is required")
class ValidateOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        """This checkout beside another git checkout, plus a stub uv."""
        scripts = root / "repo" / "scripts"
        scripts.mkdir(parents=True)
        shutil.copyfile(SCRIPT, scripts / "validate.sh")
        other = root / "other"
        (other / "scripts").mkdir(parents=True)
        subprocess.run(["git", "init", "-q", str(other)], check=True)
        bindir = root / "bin"
        bindir.mkdir()
        uv = bindir / "uv"
        uv.write_text(
            "#!/usr/bin/env bash\n"
            "pwd -P\n"
            "exit 3\n",
            encoding="utf-8",
        )
        uv.chmod(0o755)
        env = {
            **os.environ,
            "PATH": str(bindir) + os.pathsep + os.environ["PATH"],
            "TMPDIR": str(root),
        }
        return scripts, other, env

    def run_validate(self, script, cwd, env):
        return subprocess.run(
            [BASH, str(script)],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            result = self.run_validate(scripts / "validate.sh", other, env)
            self.assertEqual(result.returncode, 3,
                             result.stdout + result.stderr)
            self.assertIn(str(root / "repo"), result.stdout.splitlines())
            self.assertNotIn(str(other), result.stdout.splitlines())

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            link = other / "scripts" / "validate.sh"
            link.symlink_to(scripts / "validate.sh")
            result = self.run_validate(link, other, env)
            self.assertEqual(result.returncode, 3,
                             result.stdout + result.stderr)
            self.assertIn(str(root / "repo"), result.stdout.splitlines())
            self.assertNotIn(str(other), result.stdout.splitlines())


if __name__ == "__main__":
    unittest.main()
