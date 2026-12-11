"""Argument/table validation tests for ``probe_small_prime_pencil_mitm.cpp``.

The counter enumerates on fingerprint coordinate 1 of ``d[16][64]``, so a
degree below 2 reads uninitialized ``d[1]`` (degree 1 on a zero table
reports 28 pencils from garbage) and a degree above 16 writes past ``d``.
A degree with ``N - 3m < 0`` -- e.g. the documented ``m=9`` run pointed at a
length-16 table instead of length-32 -- recurses on a negative set size and
segfaults.  The modulus is ``p-1`` and the halving step assumes it is even.
A zero thread count prints ``pencils=0`` without searching at all, and a
missing table file segfaults on the unchecked ``fopen``.  Every such
invocation must be refused, with empty stdout, before any enumeration.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[1] / "probes" / "probe_small_prime_pencil_mitm.cpp"


def table(n, second, entry="0", extra=""):
    rows = [" ".join([entry] * n) for _ in range(n)]
    return f"{n} {second}\n" + "\n".join(rows) + "\n" + extra


class SmallPrimePencilMitmArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cxx = next((c for c in [os.environ.get("CXX"), "c++", "g++", "clang++"]
                    if c and shutil.which(c)), None)
        if not cxx:
            raise unittest.SkipTest("C++ compiler not available")
        cls.tmp = tempfile.TemporaryDirectory(prefix="pencil-mitm-test-")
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
        # Zero fingerprints: N=9, m=3 has 7 dihedral orbits of B; each leaves
        # a 6-set split as A/C of size 3 with A containing the first element:
        # C(5,2) = 10, so pencils = 70 exactly.
        path = self.write("ok.txt", table(9, 16))
        result = self.run_probe(path, "3", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(result.stdout.rstrip().endswith(
            "DONE N=9 m=3 p=17 B-orbits=7 parity-survivors=7 pencils=70"),
            result.stdout)

    def test_missing_or_malformed_arguments_refused(self):
        path = self.write("ok.txt", table(9, 16))
        for args in [(), (path,), (path, "3", "1", "x"), (path, "3x", "1"),
                     (path, "3", "x"), ("/nonexistent-table", "3", "1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_out_of_domain_shapes_refused(self):
        path = self.write("ok.txt", table(9, 16))
        len16 = self.write("len16.txt", table(16, 16))
        for args in [(path, "1", "1"),      # d[1] uninitialized
                     (path, "0", "1"),
                     (path, "17", "1"),     # past d[16]
                     (path, "4", "1"),      # N-3m = -3
                     (len16, "9", "1"),     # documented m on wrong-length table
                     (path, "3", "0"),      # prints pencils=0, searches nothing
                     (path, "3", "-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_malformed_tables_refused(self):
        cases = {
            "n65.txt": "65 16\n",                       # past ell[64][64]
            "mod0.txt": table(9, 0),                     # % MOD division by zero
            "mododd.txt": table(9, 15),                  # halving assumes p-1 even
            "entry.txt": table(9, 16, entry="16"),       # entry not below MOD
            "neg.txt": table(9, 16, entry="-1"),         # %llu wrapped this huge
            "word.txt": table(9, 16, entry="abc"),
            "short.txt": "9 16\n0 0 0\n",
            "extra.txt": table(9, 16, extra="7\n"),
            "header.txt": "nine 16\n",
        }
        for name, text in cases.items():
            with self.subTest(name=name):
                self.assert_refused(self.write(name, text), "3", "1")


if __name__ == "__main__":
    unittest.main()
