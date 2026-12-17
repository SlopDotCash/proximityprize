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


class RenamedWorkingFileTests(unittest.TestCase):
    def test_renamed_markdown_files_are_reported(self):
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
                Path("notes.txt").write_text("scratch notes\n" * 5,
                                             encoding="utf-8")
                page = Path("docs/wiki/page.md")
                page.parent.mkdir(parents=True)
                page.write_text("curated page\n" * 5, encoding="utf-8")
                run("add", "-A")
                run("commit", "-q", "-m", "base")
                run("update-ref", "refs/remotes/origin/main", "main")
                run("checkout", "-q", "-b", "topic")
                run("mv", "notes.txt", "notes.md")
                run("mv", "docs/wiki/page.md", "scratch.md")
                run("add", "-A")
                run("commit", "-q", "-m", "rename")
                self.assertEqual(
                    SCOPE.working_files("origin/main"),
                    [("notes.md", "renamed"), ("scratch.md", "renamed")])
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
