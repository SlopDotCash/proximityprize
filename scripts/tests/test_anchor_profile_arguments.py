"""Argument validation for the single-anchor profile probe.

An unknown profile fell through the dispatch and crashed on the
unbound ``out``; extra arguments were dropped; a non-positive limit
profiled an empty pool. The counter import also pointed at an
``intree_copy`` directory that does not exist in the tree, so every
run crashed with ModuleNotFoundError before doing any work.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/anchor_profile.py"


class AnchorProfileArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_import_does_not_read_caller_arguments(self):
        result = subprocess.run(
            [sys.executable, "-c", "import runpy, sys; runpy.run_path(sys.argv[1])",
             str(PROBE), "unexpected", "caller", "arguments"],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "")

    def test_invalid_arguments_refused(self):
        for args in [(), ("bogus",), ("half", "1", "EXTRA"), ("half", "abc"),
                     ("half", "0"), ("quarter", "-5")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("pool of", result.stdout)

    def test_valid_profile_still_runs(self):
        result = self.run_probe("half", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("pool of", result.stdout)


if __name__ == "__main__":
    unittest.main()
