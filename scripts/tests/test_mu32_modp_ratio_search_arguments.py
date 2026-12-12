"""Argument/table validation tests for ``probe_mu32_modp_ratio_search.cpp``.

The search sorts subset fingerprints on coordinates 1 and 2 of ``d[16][64]``
and packs complement subsets into a 32-bit mask, so ``|T|`` outside 3..16 or
a complement wider than 32 reads uninitialized fingerprints or shifts the
mask out of range -- yet still prints a confident ``DONE ... hits=`` line.
The header width ``eb`` is the 2-adic valuation of ``p-1``: ``eb=0`` makes
the mask zero so every pair is a hit, and a negative ``eb`` is an undefined
shift.  A zero thread count prints ``hits=0`` without searching at all, and
a missing table file segfaults on the unchecked ``fopen``.  Every such
invocation must be refused, with empty stdout, before any enumeration; the
documented shapes (``N=32``, ``|T|=7``, size 7/8; ``N=16``, ``|T|=3``) must
keep working.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[1] / "probes" / "probe_mu32_modp_ratio_search.cpp"


def table(n, second, entry="0", extra=""):
    rows = [" ".join([entry] * n) for _ in range(n)]
    return f"{n} {second}\n" + "\n".join(rows) + "\n" + extra


class Mu32ModpRatioSearchArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cxx = next((c for c in [os.environ.get("CXX"), "c++", "g++", "clang++"]
                    if c and shutil.which(c)), None)
        if not cxx:
            raise unittest.SkipTest("C++ compiler not available")
        cls.tmp = tempfile.TemporaryDirectory(prefix="mu32-ratio-test-")
        cls.dir = Path(cls.tmp.name)
        cls.exe = cls.dir / "probe"
        subprocess.run([cxx, "-O2", "-std=c++17", "-pthread", str(SOURCE),
                        "-o", str(cls.exe)],
                       check=True, capture_output=True, text=True, timeout=120)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def write(self, name, text):
        path = self.dir / name
        path.write_text(text)
        return str(path)

    def run_probe(self, *args):
        return subprocess.run([str(self.exe), *args], capture_output=True,
                              text=True, timeout=15)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")

    def test_valid_zero_table_exact_count(self):
        # Zero fingerprints: every disjoint pair passes.  N=8, |T|=3 has 5
        # dihedral orbits; each complement of 5 holds C(5,2)*C(3,2)/2 = 15
        # disjoint pairs, so hits = 75 exactly.
        path = self.write("ok.txt", table(8, 64))
        result = self.run_probe(path, "3", "2", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(result.stdout.rstrip().endswith(
            "DONE N=8 |T|=3 size=2 T-orbits=5 hits=75"), result.stdout)

    def test_missing_or_malformed_arguments_refused(self):
        path = self.write("ok.txt", table(8, 64))
        for args in [(), (path,), (path, "3", "2"), (path, "3", "2", "1", "x"),
                     (path, "3x", "2", "1"), (path, "3", "x", "1"),
                     ("/nonexistent-table", "3", "2", "1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_out_of_domain_shapes_refused(self):
        path = self.write("ok.txt", table(8, 64))
        wide = self.write("wide.txt", table(40, 64))
        for args in [(path, "2", "2", "1"),    # d[2] uninitialized
                     (path, "17", "2", "1"),   # past d[16]
                     (path, "3", "0", "1"),
                     (path, "3", "3", "1"),    # 2*3 > complement 5
                     (path, "3", "2", "0"),    # prints hits=0, searches nothing
                     (path, "3", "2", "-1"),
                     (wide, "3", "2", "1")]:   # complement 37 > 32-bit mask
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_malformed_tables_refused(self):
        cases = {
            "n65.txt": "65 64\n",                       # past ell[64][64]
            "eb0.txt": table(8, 0),                      # mask 0: every pair hits
            "ebneg.txt": table(8, -1),                   # undefined shift
            "eb129.txt": table(8, 129),
            "word.txt": table(8, 64, entry="abc"),       # was parsed as a number
            "short.txt": "8 64\n0 0 0\n",
            "extra.txt": table(8, 64, extra="7\n"),
            "header.txt": "eight 64\n",
        }
        for name, text in cases.items():
            with self.subTest(name=name):
                self.assert_refused(self.write(name, text), "3", "2", "1")


if __name__ == "__main__":
    unittest.main()
