#!/usr/bin/env python3
"""CLI argument spelling for kb regeneration.

argparse's default prefix matching silently accepted shortened long
options: ``--no`` and ``--no-paper`` meant ``--no-paper-stubs``, so a
mistyped flag quietly skipped scaffolding missing cited paper pages
instead of being refused. Only the documented spelling should parse.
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


class RegenerateCliAbbrevTests(unittest.TestCase):
    def test_abbreviated_options_are_rejected(self):
        for argv in (["--no"], ["--no-paper"], ["--no-paper-stub"]):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_documented_spelling_still_parses(self):
        self.assertTrue(parse(["--no-paper-stubs"]).no_paper_stubs)
        self.assertFalse(parse([]).no_paper_stubs)


if __name__ == "__main__":
    unittest.main()
