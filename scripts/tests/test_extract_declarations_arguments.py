"""Abbreviated extract_declarations flags must not be silently accepted.

argparse's default allow_abbrev=True accepted --ro/--o as --root/--out,
so a mistyped invocation wrote the declaration catalog from/to paths the
caller never spelled out instead of failing as a usage error.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "kb" / "extract_declarations.py")


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True)


class ExtractDeclarationsArgumentsTests(unittest.TestCase):
    def test_abbreviated_flags_are_refused(self):
        for args in (("--ro", "/nonexistent-xyz"),
                     ("--root", "/nonexistent-xyz", "--o", "/tmp/x.json")):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_full_spelling_and_help_still_work(self):
        result = run("--root", "/nonexistent-xyz")
        self.assertIn("Missing roots", result.stderr)
        self.assertEqual(run("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
