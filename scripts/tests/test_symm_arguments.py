"""Argument validation for the fibre-configuration stabiliser probe.

n = 0 reported stabilizer order 0 (not even the identity), exponents outside [0, n) were silently reduced mod n, and a two-fibre 'configuration' was accepted."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/symm.py"


class SymmArguments(unittest.TestCase):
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
        for args in [("0", "[[[0],[1],[2]]]"), ("8", "[[[0,99],[1],[2]]]"),
                     ("8", "[[[0],[1]]]"), ("8", "[[[0],[0],[1]]]"), ("8", "[]"), ("8", "[[[0,0],[1],[2]]]"),
                     ("8",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_valid_stabilizer_still_works(self):
        result = self.run_probe("8", "[[[0,4],[1,5],[2,6]]]")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("stabilizer order 8", result.stdout)


if __name__ == "__main__":
    unittest.main()
