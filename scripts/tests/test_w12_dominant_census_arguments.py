"""Argument and census-file validation for the W12 dominant-relation census.

Unknown arguments were ignored, and the census primes file _out_466_d4_structure.txt (absent from the repo) tracebacked with FileNotFoundError after the header printed; a short file would have produced a summary over fewer than the claimed 92 primes."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w12_dominant_relation_census.py"
CENSUS = PROBE.parent / "_out_466_d4_structure.txt"


class W12DominantCensusArguments(unittest.TestCase):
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

    def test_missing_census_file_refused_without_traceback(self):
        if CENSUS.exists():
            self.skipTest("census primes file present in this checkout")
        result = self.run_probe()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("_out_466_d4_structure.txt", result.stderr)
        self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
