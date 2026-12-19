#!/usr/bin/env python3
"""CLI argument spelling for extract_declarations.py.

argparse abbreviates long options by default, so a truncated flag
used to select paths/modes the caller never spelled. Only the
documented spellings should parse.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
SPEC = importlib.util.spec_from_file_location(
    "extract_declarations_cli", SCRIPTS_DIR / "kb/extract_declarations.py")
mod = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = mod
SPEC.loader.exec_module(mod)


def run(argv):
    with mock.patch.object(sys, "argv", ["extract_declarations.py"] + argv):
        return mod.main()


class CliAbbrevTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (['--ro', 'ArkLib'], ['--o', 'decls.json']):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        run(argv)
                self.assertEqual(ctx.exception.code, 2, argv)

    def test_help_still_parses(self):
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(SystemExit) as ctx:
                run(["--help"])
        self.assertEqual(ctx.exception.code, 0)


if __name__ == "__main__":
    unittest.main()
