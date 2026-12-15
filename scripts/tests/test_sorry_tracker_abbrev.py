"""sorry-tracker must refuse abbreviated long options.

argparse accepts any unambiguous prefix by default, so ``--diff`` ran as
``--diff-file`` and ``--dry`` as ``--dry-run``. A mistyped or shortened
invocation should fail at the command line instead of being silently
reinterpreted, matching the exact-spelling rule sibling scripts use.
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import types
import unittest
from unittest import mock


try:
    import google.generativeai  # noqa: F401
except ImportError:
    google = types.ModuleType("google")
    google.generativeai = types.ModuleType("google.generativeai")
    sys.modules.setdefault("google", google)
    sys.modules["google.generativeai"] = google.generativeai

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", Path(__file__).resolve().parents[1] / "sorry-tracker.py")
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)


class AbbreviatedArgumentTests(unittest.TestCase):
    def run_main(self, argv):
        with mock.patch.object(tracker, "check_dependencies", lambda: None), \
                mock.patch.object(sys, "argv", argv), \
                contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as caught:
                tracker.main()
        return caught.exception.code

    def test_abbreviated_diff_file_is_refused(self):
        self.assertEqual(
            self.run_main(["sorry-tracker.py", "--diff", "change.diff"]), 2)

    def test_abbreviated_dry_run_is_refused(self):
        self.assertEqual(
            self.run_main(
                ["sorry-tracker.py", "--diff-file", "change.diff", "--dry"]),
            2)

    def test_abbreviated_help_is_refused(self):
        self.assertEqual(self.run_main(["sorry-tracker.py", "--hel"]), 2)


if __name__ == "__main__":
    unittest.main()
