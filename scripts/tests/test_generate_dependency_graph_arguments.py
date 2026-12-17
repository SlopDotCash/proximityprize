"""Abbreviated generate_dependency_graph flags must not be accepted.

argparse's default allow_abbrev=True accepted --r/--output/--f as
--root/--output-dir/--format, so a mistyped invocation generated graphs
from/to paths the caller never spelled out instead of failing as a
usage error.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True)


class GenerateDependencyGraphArgumentsTests(unittest.TestCase):
    def test_abbreviated_flags_are_refused(self):
        for args in (("--r", "/nonexistent-xyz"),
                     ("--root", "/nonexistent-xyz", "--output", "/tmp/x"),
                     ("--root", "/nonexistent-xyz", "--f", "json")):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_full_spelling_and_help_still_work(self):
        result = run("--root", "/nonexistent-xyz")
        self.assertIn("--root is not an existing directory", result.stderr)
        self.assertEqual(run("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
