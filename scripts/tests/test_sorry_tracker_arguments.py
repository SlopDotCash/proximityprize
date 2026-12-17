"""Abbreviated sorry-tracker flags must not be silently accepted.

argparse's default allow_abbrev=True accepted --diff/--dry/--lab/--mod/
--ref/--web as --diff-file/--dry-run/--label/--model/--reference-url/
--web-search, so a mistyped invocation filed issues under options the
caller never spelled out instead of failing as a usage error.
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import types
import unittest
from unittest.mock import patch


try:
    import google.generativeai  # noqa: F401
except ImportError:
    google = types.ModuleType("google")
    google.generativeai = types.ModuleType("google.generativeai")
    sys.modules.setdefault("google", google)
    sys.modules["google.generativeai"] = google.generativeai

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker_arguments",
    Path(__file__).resolve().parents[1] / "sorry-tracker.py")
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)


class SorryTrackerArgumentsTests(unittest.TestCase):
    def run_main(self, *args):
        with patch.object(tracker, "check_dependencies", lambda: None), \
                patch.object(sys, "argv", ["sorry-tracker.py", *args]), \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()) as stderr:
            with self.assertRaises(SystemExit) as caught:
                tracker.main()
        return caught.exception.code, stderr.getvalue()

    def test_abbreviated_flags_are_refused(self):
        for args in (
            ("--diff", "change.diff"),
            ("--diff-file", "change.diff", "--dry"),
            ("--diff-file", "change.diff", "--lab", "proof wanted"),
            ("--diff-file", "change.diff", "--mod", "gemini-2.5-pro"),
            ("--diff-file", "change.diff", "--ref", "https://example.invalid"),
            ("--diff-file", "change.diff", "--web"),
        ):
            with self.subTest(args=args):
                code, stderr = self.run_main(*args)
                self.assertEqual(code, 2)
                self.assertTrue(
                    "unrecognized arguments" in stderr
                    or "arguments are required" in stderr, stderr)

    def test_help_still_works(self):
        code, _stderr = self.run_main("--help")
        self.assertEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
