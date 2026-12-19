#!/usr/bin/env python3
"""CLI argument validation for audit-changed-modules.py.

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

sys.path.insert(0, str(Path(__file__).parents[1]))
SPEC = importlib.util.spec_from_file_location(
    "audit_changed_cli",
    Path(__file__).parents[1] / "audit-changed-modules.py")
scope = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = scope
SPEC.loader.exec_module(scope)


def parse(argv):
    with mock.patch.object(sys, "argv", ['audit-changed-modules.py'] + argv):
        return scope.main()


class CliArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (['HEAD', '--ax'],
                     ['HEAD', '--ke', 'mirror'],
                     ['HEAD', '--ti', '5'],
                     ['HEAD', '--jo', '2']):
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
