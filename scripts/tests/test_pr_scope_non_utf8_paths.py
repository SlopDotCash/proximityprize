"""Git path names are arbitrary bytes; pr-scope must report them.

The git helper decoded output strictly, so a branch adding a file whose
name is not valid UTF-8 crashed every pr-scope command with a
UnicodeDecodeError instead of listing the changed path.
"""

from contextlib import ExitStack
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

if __package__:
    from ._git_byte_paths import track_bytes
else:
    from _git_byte_paths import track_bytes

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope_non_utf8", SCRIPT)
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


class NonUtf8PathTests(unittest.TestCase):
    def test_non_utf8_changed_path_is_reported(self):
        previous = Path.cwd()
        environment = {key: value for key, value in os.environ.items()
                       if not key.startswith("GIT_")}
        environment.update(GIT_CONFIG_NOSYSTEM="1",
                           GIT_CONFIG_GLOBAL=os.devnull)
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack, \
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
                Path("a.txt").write_text("x\n", encoding="utf-8")
                run("add", "-A")
                run("commit", "-q", "-m", "base")
                run("update-ref", "refs/remotes/origin/main", "main")
                run("checkout", "-q", "-b", "topic")
                track_bytes(Path("."), b"Bad\xff.md", b"notes\n", stack)
                run("commit", "-q", "-m", "add bad name")
                paths = [change.path for change in SCOPE.changes("origin/main")]
                self.assertEqual(len(paths), 1, paths)
                self.assertEqual(os.fsencode(paths[0]), b"Bad\xff.md")
                self.assertEqual(
                    [(os.fsencode(path), state)
                     for path, state in SCOPE.working_files("origin/main")],
                    [(b"Bad\xff.md", "added")])
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
