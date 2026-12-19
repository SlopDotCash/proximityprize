#!/usr/bin/env python3
"""CLI argument validation for pr-scope.py.

argparse abbreviates long options by default, so a truncated flag used
to select a mode the caller never spelled.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SPEC = importlib.util.spec_from_file_location(
    "pr_scope_cli",
    Path(__file__).parents[1] / "pr-scope.py")
scope = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = scope
SPEC.loader.exec_module(scope)


def parse(argv):
    return scope.main(['pr-scope.py'] + argv)


class CliArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (['summary', '--b', 'main'],
                     ['summary', '--ba', 'main'],
                     ['summary', '--bas', 'main']):
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    parse(argv)
            self.assertEqual(ctx.exception.code, 2, argv)

    def test_help_still_parses(self):
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(SystemExit) as ctx:
                parse(["--help"])
        self.assertEqual(ctx.exception.code, 0)


if __name__ == "__main__":
    unittest.main()
