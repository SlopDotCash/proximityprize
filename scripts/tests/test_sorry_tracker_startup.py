"""sorry-tracker startup errors must be reported, not masked or crashed on.

``main`` called ``check_dependencies()`` before ``parser.parse_args()``,
so on a machine without the GitHub CLI even ``--help`` exited 1 with the
missing-``gh`` message, and a malformed invocation reported the missing
dependency instead of the argparse usage error. Separately, a
``--diff-file`` path that does not exist raised an unhandled
``FileNotFoundError`` traceback out of ``find_sorries_in_diff`` instead
of the clean startup error the script's other failure paths print.
"""
import contextlib
import importlib.util
import io
import sys
import tempfile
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


def _missing_gh():
    """Stand in for check_dependencies on a machine without `gh`."""
    print("Error: The GitHub CLI ('gh') is not installed", file=sys.stderr)
    sys.exit(1)


class SorryTrackerStartup(unittest.TestCase):
    def _run_main(self, argv, dependencies=_missing_gh):
        """Run main(); return (exit code, stdout, stderr)."""
        stdout = io.StringIO()
        stderr = io.StringIO()
        code = 0
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(sorry_tracker, "check_dependencies",
                                  side_effect=dependencies), \
                contextlib.redirect_stdout(stdout), \
                contextlib.redirect_stderr(stderr):
            try:
                sorry_tracker.main()
            except SystemExit as e:
                code = e.code
        return code, stdout.getvalue(), stderr.getvalue()

    def test_help_works_without_gh(self):
        code, stdout, _stderr = self._run_main(["sorry-tracker.py", "--help"])
        self.assertEqual(code, 0)
        self.assertIn("--diff-file", stdout)

    def test_usage_error_is_not_masked_by_missing_gh(self):
        # No --diff-file: argparse must report the usage error (exit 2)
        # even when `gh` is absent, not the dependency error (exit 1).
        code, _stdout, _stderr = self._run_main(["sorry-tracker.py"])
        self.assertEqual(code, 2)

    def test_missing_diff_file_is_a_clean_error(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = str(Path(directory) / "no-such.diff")
            with mock.patch.object(sorry_tracker, "run_command",
                                   return_value="SlopDotCash/proximityprize"), \
                    mock.patch.object(sorry_tracker, "fetch_urls_content",
                                      return_value=""):
                code, _stdout, stderr = self._run_main(
                    ["sorry-tracker.py", "--diff-file", missing],
                    dependencies=lambda: None)
        self.assertEqual(code, 1)
        self.assertIn("cannot read diff file", stderr)
        self.assertIn(missing, stderr)
        self.assertNotIn("Traceback", stderr)

    def test_empty_diff_still_reports_no_sorries(self):
        with tempfile.TemporaryDirectory() as directory:
            diff = Path(directory) / "empty.diff"
            diff.write_text("", encoding="utf-8")
            with mock.patch.object(sorry_tracker, "run_command",
                                   return_value="SlopDotCash/proximityprize"), \
                    mock.patch.object(sorry_tracker, "fetch_urls_content",
                                      return_value=""):
                _code, stdout, _stderr = self._run_main(
                    ["sorry-tracker.py", "--diff-file", str(diff)],
                    dependencies=lambda: None)
        self.assertIn("No new 'sorry' statements", stdout)


if __name__ == "__main__":
    unittest.main()
