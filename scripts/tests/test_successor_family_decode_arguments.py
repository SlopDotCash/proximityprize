"""Argument-validation tests for probe_successor_family_decode.py.

The sites are the powers of g in F_p and the masks index those sites.  A
generator of smaller order repeats sites (g=64 has order 8, not 16, mod 97),
a composite modulus makes pow(a, p - 2, p) a non-inverse, and mask bits past
the last site were silently dropped; each used to print a confident bad-
scalar count for a family that does not exist.  Such invocations must be
refused, while the documented F_97 family still decodes to 19.
"""
from pathlib import Path
import subprocess
import sys
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_successor_family_decode.py")
FAMILY = ["4", "97", "8", "00e301", "002465", "00c624", "24", "33"]


class SuccessorFamilyDecodeArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60)

    def test_documented_family_runs(self):
        result = self.run_probe(*FAMILY)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("predicted 19 bad scalars", result.stdout)
        self.assertIn("exhaustive decoding finds 19", result.stdout)

    def test_invalid_domains_refused_without_output(self):
        cases = [
            ["4", "97", "64"] + FAMILY[3:],   # g has order 8, sites repeat
            ["4", "97", "2"] + FAMILY[3:],    # g^16 != 1, not mu_16 at all
            ["4", "91", "8"] + FAMILY[3:],    # composite modulus
            FAMILY[:3] + ["01e301"] + FAMILY[4:],  # mask bit 16 on 16 sites
            FAMILY[:7] + ["97"],              # constant outside F_97
            FAMILY[:7] + ["-1"],
            ["0"] + FAMILY[1:],
            FAMILY + ["extra"],
            FAMILY[:-1],
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
