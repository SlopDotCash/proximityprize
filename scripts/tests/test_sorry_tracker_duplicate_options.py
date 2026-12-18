"""sorry-tracker must refuse duplicate/abbreviated scalar options and flags.

Plain argparse ``store`` is last-wins, so ``--diff-file a --diff-file b``
silently analyzed ``b`` and ``--label x --label y`` silently filed issues
under ``y``; duplicated ``--dry-run``/``--web-search`` were accepted and
``--diff`` abbreviated ``--diff-file``. ``--reference-url`` is append and
stays repeatable.
"""
import contextlib
import importlib.util
import io
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

# Stub the optional runtime deps so importing the script needs neither.
sys.modules.setdefault("google", types.ModuleType("google"))
sys.modules.setdefault("google.generativeai", types.ModuleType("google.generativeai"))
sys.modules.setdefault("lean_lexer", types.ModuleType("lean_lexer"))

_SCRIPT = Path(__file__).resolve().parents[1] / "sorry-tracker.py"
_spec = importlib.util.spec_from_file_location("sorry_tracker", _SCRIPT)
tracker = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(tracker)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(tracker, "check_dependencies", lambda: None), \
                mock.patch.object(sys, "argv", ["sorry-tracker.py"] + argv):
            with contextlib.redirect_stderr(stderr), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = tracker.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_and_flags_are_refused(self):
        for argv in (
            ["--diff-file", "a.diff", "--diff-file", "b.diff"],
            ["--diff-file", "a.diff", "--label", "x", "--label", "y"],
            ["--diff-file", "a.diff", "--model", "m1", "--model", "m2"],
            ["--diff-file", "a.diff", "--dry-run", "--dry-run"],
            ["--diff-file", "a.diff", "--web-search", "--web-search"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--diff", "a.diff"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)

    def test_single_spelling_and_append_still_parse(self):
        with mock.patch.object(tracker, "run_command", return_value="o/r"), \
                mock.patch.object(tracker, "fetch_urls_content", return_value=""), \
                mock.patch.object(tracker, "find_sorries_in_diff", return_value=[]):
            code, _ = self.run_main([
                "--diff-file", "a.diff", "--dry-run",
                "--reference-url", "https://example.com/a",
                "--reference-url", "https://example.com/b",
            ])
        self.assertIsNone(code)


if __name__ == "__main__":
    unittest.main()
