"""update-style-exceptions.sh must regenerate its own checkout's baseline.

The script resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
truncated and rewrote that checkout's ``scripts/style-exceptions.txt``
from that tree's sources, while its own checkout's baseline was never
regenerated -- the same wrong-checkout trap ``scripts/pg-warm.sh``
already resolves its own directory to avoid, except this script writes
a file in the tree it picks.

Each tree gets a stub ``lint-style.py`` that reports one exception for
the file it is handed, so a successful run replaces that tree's
baseline sentinel with the stub's line. The tree whose baseline
changes is the checkout the script chose.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
GIT = shutil.which("git")
SCRIPT = Path(__file__).resolve().parents[1] / "update-style-exceptions.sh"
STUB_LINE = "ArkLib/Data/CodingTheory/ProximityGap.lean : 1 : stub-rule"


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class UpdateStyleExceptionsOwnCheckout(unittest.TestCase):
    def make_tree(self, root, sentinel):
        scripts = root / "scripts"
        scripts.mkdir(parents=True)
        (scripts / "style-exceptions.txt").write_text(
            sentinel + "\n", encoding="utf-8")
        stub = scripts / "lint-style.py"
        stub.write_text(
            "#!/usr/bin/env bash\n"
            "printf '%s : 1 : stub-rule\\n' \"$1\"\n",
            encoding="utf-8",
        )
        stub.chmod(0o755)
        subprocess.run([GIT, "init", "-q", str(root)], check=True)
        return scripts

    def make_trees(self, root):
        """This checkout beside another git checkout, each with a stub."""
        scripts = self.make_tree(root / "repo", "own-sentinel")
        shutil.copyfile(SCRIPT, scripts / "update-style-exceptions.sh")
        other = root / "other"
        self.make_tree(other, "other-sentinel")
        env = {**os.environ, "TMPDIR": str(root)}
        return scripts, other, env

    def run_script(self, script, cwd, env):
        return subprocess.run(
            [BASH, str(script)],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    def assert_own_baseline_regenerated(self, root, other, result):
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)
        own = (root / "repo" / "scripts" / "style-exceptions.txt")
        self.assertEqual(own.read_text(encoding="utf-8"), STUB_LINE + "\n")
        theirs = other / "scripts" / "style-exceptions.txt"
        self.assertEqual(theirs.read_text(encoding="utf-8"),
                         "other-sentinel\n")

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            result = self.run_script(
                scripts / "update-style-exceptions.sh", other, env)
            self.assert_own_baseline_regenerated(root, other, result)

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts, other, env = self.make_trees(root)
            link = other / "scripts" / "update-style-exceptions.sh"
            link.symlink_to(scripts / "update-style-exceptions.sh")
            result = self.run_script(link, other, env)
            self.assert_own_baseline_regenerated(root, other, result)


if __name__ == "__main__":
    unittest.main()
