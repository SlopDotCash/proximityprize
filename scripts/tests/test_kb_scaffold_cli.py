"""CLI argument validation for knowledge-base paper scaffolding."""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["scaffold_paper.py", *argv]):
        return scaffold_paper.parse_args()


class ScaffoldCliTests(unittest.TestCase):
    def test_key_and_all_missing_are_rejected(self):
        # Previously the positional key was silently ignored and every
        # missing paper was scaffolded instead of just the named one.
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as ctx:
                parse(["SomeKey2024", "--all-missing"])
        self.assertEqual(ctx.exception.code, 2)

    def test_force_and_all_missing_are_rejected(self):
        # Previously --force was silently dropped on the --all-missing
        # path, so existing files were left untouched despite the flag.
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as ctx:
                parse(["--all-missing", "--force"])
        self.assertEqual(ctx.exception.code, 2)

    def test_abbreviated_arguments_are_rejected(self):
        # argparse abbreviates long options by default, so --f used to
        # mean --force (overwrite) and --all meant --all-missing.
        for argv in (["SomeKey2024", "--f"], ["--all"], ["--ref", "x.json"],
                     ["--b", "x.bib"]):
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    parse(argv)
            self.assertEqual(ctx.exception.code, 2, argv)

    def test_supported_combinations_still_parse(self):
        args = parse(["--all-missing"])
        self.assertTrue(args.all_missing)
        self.assertIsNone(args.key)
        self.assertFalse(args.force)

        args = parse(["SomeKey2024", "--force"])
        self.assertEqual(args.key, "SomeKey2024")
        self.assertTrue(args.force)
        self.assertFalse(args.all_missing)

        args = parse(["SomeKey2024"])
        self.assertEqual(args.key, "SomeKey2024")
        self.assertFalse(args.force)
        self.assertFalse(args.all_missing)


if __name__ == "__main__":
    unittest.main()
