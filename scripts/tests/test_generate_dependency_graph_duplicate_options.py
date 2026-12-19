"""Graph-generator options may each be given only once, spelled in full.

Plain ``store`` is last-wins, so ``--root a --root b`` silently scanned
the second tree and dropped the first, and argparse abbreviation
accepted ``--form`` for ``--format``. Each option names one value, so
a repeat or an abbreviation is ambiguous, not an override.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gen


class DuplicateOptionTests(unittest.TestCase):
    def _main(self, argv):
        with (
            mock.patch.object(sys, "argv", ["generate_dependency_graph.py", *argv]),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            return gen.main()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--root", "a", "--root", "b"],
            ["--output-dir", "a", "--output-dir", "b"],
            ["--format", "dot", "--format", "json"],
            ["--format=dot", "--format=json"],
        ):
            with self.subTest(argv=argv), self.assertRaises(SystemExit) as caught:
                self._main(argv)
            self.assertEqual(caught.exception.code, 2)

    def test_abbreviated_options_are_refused(self):
        for argv in (["--roo", "a"], ["--output", "a"], ["--form", "json"]):
            with self.subTest(argv=argv), self.assertRaises(SystemExit) as caught:
                self._main(argv)
            self.assertEqual(caught.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
