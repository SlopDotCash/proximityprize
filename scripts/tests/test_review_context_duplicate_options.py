"""review_context must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so a repeated
``--citations-json``, ``--references-json`` or ``--format`` silently
re-aimed the run at the second value. ``--keys``/``--files`` are
documented repeatable (``append``) and stay repeatable.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context


class DuplicateOptionsTests(unittest.TestCase):
    def parse(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["review_context.py"] + argv):
            with contextlib.redirect_stderr(stderr):
                try:
                    return review_context.parse_args(), stderr.getvalue()
                except SystemExit as error:
                    return error.code, stderr.getvalue()

    def test_duplicate_scalar_options_are_refused(self):
        for argv in (
            ["--citations-json", "a.json", "--citations-json", "b.json"],
            ["--references-json", "a.json", "--references-json", "b.json"],
            ["--format", "shell", "--format", "review"],
        ):
            code, err = self.parse(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_repeatable_append_options_still_work(self):
        args, _ = self.parse(["--keys", "a", "--keys", "b", "--files", "x", "--files", "y"])
        self.assertEqual(args.keys, ["a", "b"])
        self.assertEqual(args.files, ["x", "y"])
        self.assertEqual(args.format, "shell")


if __name__ == "__main__":
    unittest.main()
