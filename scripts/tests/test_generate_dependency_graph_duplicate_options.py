"""generate_dependency_graph must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so a repeated ``--root``,
``--output-dir`` or ``--format`` silently re-aimed graph generation
at the second value; ``--form`` also abbreviated ``--format``.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dependency_analysis"))
import generate_dependency_graph as graph


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["generate_dependency_graph.py"] + argv):
            with contextlib.redirect_stderr(stderr):
                with contextlib.redirect_stdout(io.StringIO()):
                    try:
                        code = graph.main()
                    except SystemExit as error:
                        code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--root", "a", "--root", "b"],
            ["--output-dir", "a", "--output-dir", "b"],
            ["--format", "dot", "--format", "json"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--form", "dot"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)


if __name__ == "__main__":
    unittest.main()
