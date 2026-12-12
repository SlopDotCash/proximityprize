"""Argument validation for the top-modes population probe.

The case name was only looked up after importing the (absent) intree_copy modules, so a typo'd or missing case tracebacked with ModuleNotFoundError instead of a usage message, and extra arguments were silently treated as the signed-mode flag."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/top_modes.py"


class TopModesArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        for args in [(), ("bogus",), ("h128", "typo"), ("h128", "signed", "extra")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertTrue("usage:" in result.stderr or "unknown case" in result.stderr, result.stderr)


if __name__ == "__main__":
    unittest.main()
