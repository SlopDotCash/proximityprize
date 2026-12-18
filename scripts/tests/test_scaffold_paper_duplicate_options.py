"""scaffold_paper must refuse duplicate scalar/flag options.

Plain argparse ``store`` is last-wins, so a repeated
``--references-json``/``--bib`` silently re-aimed scaffolding at the
second input, and ``--force --force``/``--all-missing --all-missing``
were accepted as one flag. Each option names one value/switch.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class DuplicateOptionsTests(unittest.TestCase):
    def parse(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["scaffold_paper.py"] + argv):
            with contextlib.redirect_stderr(stderr):
                try:
                    return scaffold_paper.parse_args(), stderr.getvalue()
                except SystemExit as error:
                    return error.code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--references-json", "a.json", "--references-json", "b.json"],
            ["--bib", "a.bib", "--bib", "b.bib"],
            ["somekey", "--force", "--force"],
            ["--all-missing", "--all-missing"],
        ):
            code, err = self.parse(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_single_options_still_parse(self):
        args, _ = self.parse(["somekey", "--force"])
        self.assertEqual(args.key, "somekey")
        self.assertTrue(args.force)
        self.assertFalse(args.all_missing)


if __name__ == "__main__":
    unittest.main()
