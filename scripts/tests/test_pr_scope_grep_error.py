"""pr-scope stale-refs must not read a failed git grep as no references.

git grep exits 1 for no matches and >1 for an error. The sweep used
check=False and never looked at the return code, so an error (a bad
object, an unreadable index) produced empty stdout and was reported
as "no stale references" -- the one answer the command exists to
rule out.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope", SCRIPT)
assert SPEC and SPEC.loader
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


def fake_git_factory(grep_result):
    def fake_git(*args, check=True):
        if args[:1] == ("ls-files",):
            return subprocess.CompletedProcess(args, 0, "", "")
        if args[:1] == ("grep",):
            return grep_result
        return subprocess.CompletedProcess(args, 0, "", "")

    return fake_git


class StaleRefsGrepErrorTests(unittest.TestCase):
    def test_grep_error_is_not_no_references(self):
        grep = subprocess.CompletedProcess(
            ("grep",), 128, "", "fatal: unable to read index\n")
        with mock.patch.object(
                SCOPE, "deleted_paths", return_value=["ArkLib/Foo.lean"]), \
                mock.patch.object(SCOPE, "git", fake_git_factory(grep)):
            with self.assertRaises(SystemExit) as caught:
                SCOPE.stale_references("origin/main")
        self.assertIn("unable to read index", str(caught.exception))

    def test_grep_no_matches_still_returns_empty(self):
        grep = subprocess.CompletedProcess(("grep",), 1, "", "")
        with mock.patch.object(
                SCOPE, "deleted_paths", return_value=["ArkLib/Foo.lean"]), \
                mock.patch.object(SCOPE, "git", fake_git_factory(grep)):
            self.assertEqual(SCOPE.stale_references("origin/main"), [])


if __name__ == "__main__":
    unittest.main()
