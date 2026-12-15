"""build-project.sh must build its own checkout, not the caller's.

The script used to ``cd`` to ``git rev-parse --show-toplevel``, which
resolves the caller's tree: invoking it by path (or through a symlink)
from inside another checkout built that checkout and reported success
for a tree it never looked at. It now resolves its own directory,
following symlinks, and builds the checkout it lives in.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "build-project.sh"


class BuildProjectOwnCheckout(unittest.TestCase):
    def make_repo(self, root):
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        scripts = root / "scripts"
        scripts.mkdir(parents=True)
        shutil.copy2(SCRIPT, scripts / "build-project.sh")
        lake = scripts / "lake-locked.sh"
        # Record which tree was built: the stub runs in the tree the
        # wrapper cd'ed to, so its marker lands in that tree's root.
        lake.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "pwd -P > built-tree.txt\n"
        )
        lake.chmod(0o755)

    def assert_builds_own(self, invoke):
        with tempfile.TemporaryDirectory() as directory:
            own = Path(directory) / "own"
            caller = Path(directory) / "caller"
            self.make_repo(own)
            self.make_repo(caller)
            result = subprocess.run(
                ["bash", str(invoke(own, caller))],
                cwd=caller, env=dict(os.environ, TMPDIR=directory),
                text=True, capture_output=True, check=False,
            )
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            # The own tree was built, not the caller's.
            self.assertEqual(
                (own / "built-tree.txt").read_text(encoding="utf-8").strip(),
                str(own.resolve()))
            self.assertFalse((caller / "built-tree.txt").exists())

    def test_invoked_from_another_checkout_builds_its_own(self):
        self.assert_builds_own(
            lambda own, caller: own / "scripts" / "build-project.sh")

    def test_invoked_through_symlink_builds_its_own(self):
        def via_link(own, caller):
            link = caller / "build-project-link.sh"
            link.symlink_to(own / "scripts" / "build-project.sh")
            return link
        self.assert_builds_own(via_link)


if __name__ == "__main__":
    unittest.main()
