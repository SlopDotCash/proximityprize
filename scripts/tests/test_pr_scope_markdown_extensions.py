"""Working Markdown files keep every Markdown spelling.

GitHub renders ``.MD`` and ``.markdown`` (any case) as Markdown, the
same spellings the docs-integrity check accepts. ``working_files``
matched only a lowercase ``.md`` suffix, and its untracked scan asked
Git for ``*.md`` alone, so an added ``NOTES.markdown`` and an
untracked ``scratch.MD`` never appeared in the working-files report
the summary tells the author to act on.
"""
import contextlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope_markdown", SCRIPT)
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


def run(*args):
    subprocess.run(["git", *args], check=True, capture_output=True)


@contextlib.contextmanager
def repository():
    previous = Path.cwd()
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith("GIT_")}
    environment.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    with tempfile.TemporaryDirectory() as directory, \
            mock.patch.dict(os.environ, environment, clear=True):
        os.chdir(directory)
        try:
            run("init", "-q", "-b", "main", "--template=")
            run("config", "user.email", "test@example.org")
            run("config", "user.name", "Test")
            run("config", "commit.gpgsign", "false")
            run("config", "core.hooksPath", os.devnull)
            Path("README.md").write_text("r\n", encoding="utf-8")
            run("add", "-A")
            run("commit", "-q", "-m", "base")
            run("remote", "add", "origin",
                "https://github.com/Verified-zkEVM/ArkLib.git")
            run("update-ref", "refs/remotes/origin/main", "main")
            run("checkout", "-q", "-b", "topic")
            yield
        finally:
            os.chdir(previous)


class MarkdownExtensionTests(unittest.TestCase):
    def test_added_and_untracked_markdown_spellings_are_reported(self):
        with repository():
            Path("NOTES.markdown").write_text("n\n", encoding="utf-8")
            run("add", "NOTES.markdown")
            run("commit", "-q", "-m", "notes")
            Path("scratch.MD").write_text("s\n", encoding="utf-8")
            Path("draft.Md").write_text("d\n", encoding="utf-8")
            self.assertEqual(
                SCOPE.working_files("origin/main"),
                [("NOTES.markdown", "added"),
                 ("draft.Md", "untracked"),
                 ("scratch.MD", "untracked")])


if __name__ == "__main__":
    unittest.main()
