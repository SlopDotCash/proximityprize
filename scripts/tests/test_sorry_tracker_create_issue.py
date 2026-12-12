"""Duplicate check in sorry-tracker's create_github_issue must not kill the run.

`gh issue list` exits 0 with `[]` when nothing matches, so a failure of that
lookup is a real error (network, auth, rate limit), not "no duplicates". The
old code routed the lookup through run_command(), which calls sys.exit(1) on
any failure, so the CalledProcessError handler below it was dead code and one
transient `gh` blip aborted the whole tracker run (SystemExit also escapes
the `except Exception` handler in process_sorries, which runs this in a
worker thread). The check must instead skip just that one issue.
"""
import importlib.util
import subprocess
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]

# google.generativeai is only used when sorry-tracker calls the Gemini API;
# stub it so the module imports without the package installed.
if "google.generativeai" not in sys.modules:
    _genai = types.ModuleType("google.generativeai")
    _genai.GenerativeModel = object
    _google = types.ModuleType("google")
    _google.generativeai = _genai
    sys.modules["google"] = _google
    sys.modules["google.generativeai"] = _genai

spec = importlib.util.spec_from_file_location("sorry_tracker", SCRIPTS / "sorry-tracker.py")
sorry_tracker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sorry_tracker)


def _completed(cmd, stdout=""):
    return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")


class CreateGithubIssueDuplicateCheck(unittest.TestCase):
    def _calls(self, list_stdout, list_error=None):
        """Run create_github_issue with a stubbed `gh`; return the `gh` calls made."""
        calls: list[list[str]] = []

        def fake_run(cmd, **kwargs):
            calls.append(cmd)
            if cmd[:3] == ["gh", "issue", "list"]:
                if list_error is not None:
                    raise subprocess.CalledProcessError(1, cmd, stderr=list_error)
                return _completed(cmd, stdout=list_stdout)
            if cmd[:3] == ["gh", "issue", "create"]:
                return _completed(cmd, stdout="https://github.com/x/y/issues/1")
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_run):
            sorry_tracker.create_github_issue(
                "Proof obligation for `foo` in `ArkLib/Foo.lean`",
                "body",
                "SlopDotCash/proximityprize",
                "proof wanted",
                "foo@ArkLib/Foo.lean",
            )
        return calls

    def test_failed_duplicate_check_skips_issue_without_exiting(self):
        # A transient `gh` failure must not raise SystemExit (which would
        # abort the whole tracker run) and must not create the issue.
        calls = self._calls("", list_error="HTTP 502 Bad Gateway")
        self.assertEqual(calls, [["gh", "issue", "list", "--search",
                                  '"<!-- sorry-tracker-id: foo@ArkLib/Foo.lean -->" '
                                  "in:body repo:SlopDotCash/proximityprize is:open",
                                  "--json", "number"]])

    def test_no_duplicate_creates_issue(self):
        calls = self._calls("[]")
        creates = [c for c in calls if c[:3] == ["gh", "issue", "create"]]
        self.assertEqual(len(creates), 1)
        self.assertIn("<!-- sorry-tracker-id: foo@ArkLib/Foo.lean -->",
                      " ".join(creates[0]))

    def test_existing_duplicate_skips_create(self):
        calls = self._calls('[{"number": 42}]')
        self.assertEqual([c for c in calls if c[:3] == ["gh", "issue", "create"]], [])

    def test_unparseable_list_output_skips_create(self):
        # Fail closed: never create a possible duplicate on garbage output.
        calls = self._calls("not json at all")
        self.assertEqual([c for c in calls if c[:3] == ["gh", "issue", "create"]], [])


if __name__ == "__main__":
    unittest.main()
