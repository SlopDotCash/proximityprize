#!/usr/bin/env python3
"""CLI argument validation for knowledge-base regeneration.

argparse abbreviates long options by default, so --no-p used to mean
--no-paper-stubs: a truncated flag silently skipped scaffolding the
missing cited paper pages. The sibling kb CLIs (scaffold_paper,
sync_from_bib) already refuse abbreviated arguments.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["regenerate.py", *argv]):
        return regenerate.parse_args()


class RegenerateCliTests(unittest.TestCase):
    def test_abbreviated_arguments_are_rejected(self):
        for argv in (["--no-p"], ["--no-paper"], ["--no"]):
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    parse(argv)
            self.assertEqual(ctx.exception.code, 2, argv)

    def test_supported_combinations_still_parse(self):
        self.assertFalse(parse([]).no_paper_stubs)
        self.assertTrue(parse(["--no-paper-stubs"]).no_paper_stubs)


if __name__ == "__main__":
    unittest.main()
