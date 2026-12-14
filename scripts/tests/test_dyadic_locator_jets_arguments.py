"""Argument validation for the dyadic locator jets probe.

--r, --mca and --characteristic-log were silently ignored without
--length-log: the full default control suite ran and printed its
verdicts as if the requested parameters had been used.  Out-of-range
--length-log / --r values died with a bare ValueError traceback from
finite_test instead of a usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dyadic_locator_jets.py"


class DyadicLocatorJetsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_parameter_flags_require_length_log(self):
        for args in [("--r", "5"), ("--r", "2"), ("--mca",),
                     ("--characteristic-log", "10")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_out_of_range_parameters_refused(self):
        for args in [("--length-log", "3"), ("--length-log", "-1"),
                     ("--length-log", "64", "--r", "1"),
                     ("--length-log", "64", "--r", "0")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_finite_test_still_works(self):
        result = self.run_probe("--length-log", "64", "--r", "3")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("'saving_bits': 42", result.stdout)

    def test_default_r_still_applies(self):
        result = self.run_probe("--length-log", "30",
                                "--characteristic-log", "254")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("No nontrivial bound with these parameters.",
                      result.stdout)


if __name__ == "__main__":
    unittest.main()
