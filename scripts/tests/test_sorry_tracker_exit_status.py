"""A failed issue creation must fail the sorry-tracker run.

``create_github_issue`` printed the ``gh`` error and returned ``None``
whether the issue was created, already existed, or could not be
created at all (a nonexistent ``--label``, an auth or rate-limit
failure), and ``process_sorries`` swallowed per-sorry exceptions the
same way. ``main`` therefore printed "All done! Named issues have
been created." and exited 0 even when every creation had failed, so
a scheduled run that tracked nothing looked successful.
"""
import importlib.util
import subprocess
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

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

SORRY = {
    "file_path": "ArkLib/Foo.lean",
    "line_num": 3,
    "decl_name": "foo",
    "stable_id": "foo@ArkLib/Foo.lean",
    "snippet": "theorem foo : True := by\n  sorry",
    "full_content": "theorem foo : True := by\n  sorry\n",
    "imports_context": "",
}
ARGS = types.SimpleNamespace(model="gemini-2.5-pro", label="proof wanted")


def _completed(cmd, stdout=""):
    return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")


class SorryTrackerExitStatus(unittest.TestCase):
    def _process(self, list_stdout="[]", list_error=None, create_error=None):
        calls = []

        def fake_run(cmd, **kwargs):
            calls.append(cmd)
            if cmd[:3] == ["gh", "issue", "list"]:
                if list_error is not None:
                    raise subprocess.CalledProcessError(1, cmd, stderr=list_error)
                return _completed(cmd, stdout=list_stdout)
            if cmd[:3] == ["gh", "issue", "create"]:
                if create_error is not None:
                    raise subprocess.CalledProcessError(1, cmd, stderr=create_error)
                return _completed(cmd, stdout="https://github.com/x/y/issues/1")
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_run), \
                mock.patch.object(sorry_tracker, "generate_ai_analysis",
                                  return_value="analysis"):
            failures = sorry_tracker.process_sorries(
                [SORRY], "SlopDotCash/proximityprize", "", ARGS)
        return failures, calls

    def test_failed_create_counts_as_failure(self):
        failures, calls = self._process(
            create_error="could not add label: 'proof wanted' not found")
        self.assertEqual(failures, 1)
        self.assertEqual(
            len([c for c in calls if c[:3] == ["gh", "issue", "create"]]), 1)

    def test_failed_duplicate_check_counts_as_failure(self):
        failures, calls = self._process(list_error="HTTP 502 Bad Gateway")
        self.assertEqual(failures, 1)
        self.assertEqual(
            [c for c in calls if c[:3] == ["gh", "issue", "create"]], [])

    def test_successful_create_reports_no_failure(self):
        failures, _calls = self._process()
        self.assertEqual(failures, 0)

    def test_existing_duplicate_is_not_a_failure(self):
        failures, calls = self._process(list_stdout='[{"number": 42}]')
        self.assertEqual(failures, 0)
        self.assertEqual(
            [c for c in calls if c[:3] == ["gh", "issue", "create"]], [])

    def test_main_exits_nonzero_when_creation_fails(self):
        def fake_run(cmd, **kwargs):
            if cmd[:3] == ["gh", "issue", "list"]:
                return _completed(cmd, stdout="[]")
            if cmd[:3] == ["gh", "issue", "create"]:
                raise subprocess.CalledProcessError(1, cmd, stderr="rate limited")
            raise AssertionError(f"unexpected command: {cmd}")

        argv = ["sorry-tracker.py", "--diff-file", "change.diff"]
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(sorry_tracker, "check_dependencies"), \
                mock.patch.object(sorry_tracker, "run_command",
                                  return_value="SlopDotCash/proximityprize"), \
                mock.patch.object(sorry_tracker, "find_sorries_in_diff",
                                  return_value=[SORRY]), \
                mock.patch.object(sorry_tracker, "generate_ai_analysis",
                                  return_value="analysis"), \
                mock.patch("subprocess.run", side_effect=fake_run):
            self.assertEqual(sorry_tracker.main(), 1)


if __name__ == "__main__":
    unittest.main()
