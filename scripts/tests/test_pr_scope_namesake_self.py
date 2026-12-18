"""An unstaged deletion must not be reported as its own namesake.

``git ls-files`` still lists a worktree-deleted path, so the basename
namesake search found the deleted file itself and stale-refs labelled
the hit "basename, also the name of <the deleted path itself>".
"""
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope", SCRIPT)
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


class NamesakeSelfTests(unittest.TestCase):
    def test_unstaged_deletion_is_not_its_own_namesake(self):
        previous = Path.cwd()
        environment = {key: value for key, value in os.environ.items()
                       if not key.startswith("GIT_")}
        environment.update(GIT_CONFIG_NOSYSTEM="1",
                           GIT_CONFIG_GLOBAL=os.devnull)
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(os.environ, environment, clear=True):
            os.chdir(directory)
            try:
                def run(*args):
                    subprocess.run(["git", *args], check=True,
                                   capture_output=True)
                run("init", "-q", "-b", "main", "--template=")
                run("config", "user.email", "test@example.org")
                run("config", "user.name", "Test")
                run("config", "commit.gpgsign", "false")
                gadget = Path("ArkLib/Foo/Gadget.lean")
                gadget.parent.mkdir(parents=True)
                gadget.write_text("def g := 1\n", encoding="utf-8")
                Path("docs").mkdir()
                Path("docs/page.md").write_text(
                    "Refer to `Gadget.lean`.\n", encoding="utf-8")
                run("add", "-A")
                run("commit", "-q", "-m", "base")
                run("update-ref", "refs/remotes/origin/main", "main")
                run("checkout", "-q", "-b", "topic")
                gadget.unlink()  # unstaged deletion: still in the index
                hits = SCOPE.stale_references("origin/main")
                kinds = [kind for path, kind, _ in hits
                         if path == "ArkLib/Foo/Gadget.lean"]
                self.assertIn("basename", kinds)
                self.assertNotIn(
                    "basename, also the name of ArkLib/Foo/Gadget.lean",
                    kinds)
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
