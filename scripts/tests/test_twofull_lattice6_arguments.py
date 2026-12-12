"""Argument validation for the two-full-fibre census (lattice6).

A lone NPROC was silently dropped (the shard ran unsharded and
overwrote the full census file), a PID outside [0, NPROC) wrote an
empty shard file, a negative tmin reported fibres below the stated
minimum, and a non-power-of-two n tracebacked on an assert.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/twofull_lattice6.py"


class TwofullLattice6Arguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for args in [("8", "3", "13", "2"), ("8", "3", "13", "2", "5"),
                         ("8", "-1"), ("12", "3"), ("8", "3", "-1"),
                         ("8", "3", "13", "2", "0", "EXTRA")]:
                with self.subTest(args=args):
                    self.assert_refused(*args, cwd=directory)
            self.assertEqual(list(Path(directory).glob("*.json")), [])

    def test_valid_census_still_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_probe("8", "3", cwd=directory)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("n=8 tmin=3", result.stdout)
            self.assertTrue((Path(directory) / "twofull3_n8_t3.json").is_file())



if __name__ == "__main__":
    unittest.main()
