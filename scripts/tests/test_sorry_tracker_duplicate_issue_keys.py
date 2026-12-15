"""Existing-issue JSON with duplicate keys establishes no duplicate."""
import contextlib
import importlib.util
import io
import subprocess
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
sys.modules.setdefault("google", types.ModuleType("google"))
sys.modules.setdefault("google.generativeai", types.ModuleType("generativeai"))
SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", SCRIPTS / "sorry-tracker.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class SorryTrackerDuplicateIssueKeysTests(unittest.TestCase):
    def run_check(self, stdout):
        calls = []

        def fake_run(command, **kwargs):
            calls.append(command)
            return subprocess.CompletedProcess(command, 0, stdout=stdout, stderr="")

        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(MODULE.subprocess, "run", fake_run):
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                MODULE.create_github_issue(
                    "title", "body", "owner/repo", "proof wanted", "stable-1")
        return calls, out.getvalue(), err.getvalue()

    def test_duplicate_number_keys_fail_closed(self):
        for stdout in (
            '[{"number": 7, "number": 8}]',
            '[{"number": 7}, {"number": 8, "number": 9}]',
        ):
            with self.subTest(stdout=stdout):
                calls, out, err = self.run_check(stdout)
                self.assertEqual(len(calls), 1)
                self.assertNotIn("already exists", out)
                self.assertIn("Error checking for existing issues", err)

    def test_valid_existing_issue_still_skips_creation(self):
        calls, out, err = self.run_check('[{"number": 7}]')
        self.assertEqual(len(calls), 1)
        self.assertIn("Issue #7 already exists", out)
        self.assertEqual(err, "")


if __name__ == "__main__":
    unittest.main()
