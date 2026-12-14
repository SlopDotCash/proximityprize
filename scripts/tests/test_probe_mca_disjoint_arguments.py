"""probe_mca_disjoint probe argument validation.

The probe takes no arguments. Abbreviated long options such as --h must not
be silently accepted as --help; only the exact -h/--help spellings work."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mca_disjoint.py"


class ProbeMcaDisjointArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertEqual(result.stdout, '')
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_help_arguments_refused(self):
        for args in [("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
