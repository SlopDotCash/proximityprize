#!/usr/bin/env python3
"""CLI argument validation for residual_census.py.

argparse abbreviates long options by default, so a truncated flag
used to select an output path the caller never spelled: ``--o``
meant ``--out`` and ``--w`` meant ``--wiki-out``, the files the
census overwrites.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SPEC = importlib.util.spec_from_file_location(
    "residual_census_cli",
    Path(__file__).parents[1] / "residual_census.py")
census = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = census
SPEC.loader.exec_module(census)


def parse(argv):
    with mock.patch.object(sys, "argv", ["residual_census.py"] + argv):
        return census.main()


class CliArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (["--r", "."],
                     ["--o", "census.json"],
                     ["--w", "residual-census.md"]):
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
