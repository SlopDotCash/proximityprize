"""Argument and census-file validation for the W12 binomial bad-prime refutation.

Unknown arguments were ignored, and the census primes file _out_466_d4_structure.txt (absent from the repo) tracebacked with FileNotFoundError only after section 1 had already printed its ALL MATCH verdict."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w12_binomial_bad_prime_refutation.py"
CENSUS = PROBE.parent / "_out_466_d4_structure.txt"


class W12BinomialCensusArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_unknown_arguments_refused(self):
        result = self.run_probe("--bogus")
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_missing_and_invalid_census_data_refused_before_solver_import(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / PROBE.name
            script.write_bytes(PROBE.read_bytes())
            census = script.with_name(CENSUS.name)
            for payload in (None, b"\xff", b"1081153 1 1 x 1 1 1 end\n" * 92):
                if payload is not None:
                    census.write_bytes(payload)
                result = subprocess.run([sys.executable, "-S", str(script)],
                                        capture_output=True, text=True, timeout=60)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn(CENSUS.name, result.stderr)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
