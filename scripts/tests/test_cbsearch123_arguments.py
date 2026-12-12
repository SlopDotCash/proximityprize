"""Argument and repfile validation for cbsearch.c / cbsearch2.c / cbsearch3.c.

The cbsearch4 sibling was hardened in an earlier change; these three kept
the old behaviour: cbsearch accepted g=1 (all points collapse to 1, not
mu_n), a composite p, and p=0 (SIGFPE); all three silently dropped
malformed repfile lines (shifting chunk indices), accepted masks with
bits at or above n, inverted/negative ranges, trailing junk and extra
arguments, and skipped D > 8 shapes silently -- every one still printing
DONE as if the search were complete.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIR = ROOT / "scripts/probes/cubic_benefit_char0"
# Element of exact order 8 modulo P = 2013265921 (cbsearch2/3), and
# modulo 97 (cbsearch, whose p is a runtime argument).
G8 = 420899707


class Cbsearch123Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        cls.bin = {}
        for name in ("cbsearch", "cbsearch2", "cbsearch3"):
            out = str(cls.dir / name)
            subprocess.run(["cc", "-O2", "-o", out, str(DIR / (name + ".c"))],
                           check=True, capture_output=True, text=True)
            cls.bin[name] = out
        (cls.dir / "reps.txt").write_text("7\nb\nd\n")
        (cls.dir / "reps_bad.txt").write_text("7\nzz\nb\n")
        (cls.dir / "reps_big.txt").write_text("103\n")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, name, *args):
        return subprocess.run([self.bin[name], *map(str, args)],
                              capture_output=True, text=True, timeout=120)

    def args(self, name, reps="reps.txt", start=0, end=3, *extra):
        if name == "cbsearch":
            return (8, 4, 6, 97, 33, self.dir / reps, start, end, *extra)
        return (8, 4, 6, G8, self.dir / reps, start, end, *extra)

    def test_valid_runs(self):
        for name in self.bin:
            r = self.run_probe(name, *self.args(name))
            self.assertEqual(r.returncode, 0, (name, r.stderr))
            self.assertIn("DONE leaves=60 hits=0", r.stdout, name)

    def test_refuses_bad_ranges_and_repfile(self):
        for name in self.bin:
            for a in (self.args(name, start=3, end=0),
                      self.args(name, start=-5, end=-1),
                      self.args(name, reps="reps_bad.txt"),
                      self.args(name, reps="reps_big.txt")):
                r = self.run_probe(name, *a)
                self.assertNotEqual(r.returncode, 0, (name, a))
                self.assertNotIn("DONE", r.stdout, (name, a))

    def test_refuses_malformed_arguments(self):
        reps = self.dir / "reps.txt"
        cases = {
            "cbsearch": [("8x", 4, 6, 97, 33, reps, 0, 3),
                         (65, 4, 6, 97, 33, reps, 0, 3),
                         (8, 4, 6, 97, 33, reps, 0, 3, 99),
                         (8, 4, 6, 97, 33, reps, 0, 3, -5),
                         (8, 4, 6, 97, 33, reps, 0, 3, 1, "extra")],
            "cbsearch2": [("8x", 4, 6, G8, reps, 0, 3),
                          (65, 4, 6, G8, reps, 0, 3),
                          (8, -1, 6, G8, reps, 0, 3),
                          (8, 4, 6, 1, reps, 0, 3),
                          (8, 4, 6, G8, reps, 0, 3, "extra")],
            "cbsearch3": [("8x", 4, 6, G8, reps, 0, 3),
                          (65, 4, 6, G8, reps, 0, 3),
                          (8, 4, 6, 1, reps, 0, 3),
                          (8, 4, 6, G8, reps, 0, 3, 5, 2),
                          (8, 4, 6, G8, reps, 0, 3, 0, 99, "extra")],
        }
        for name, argsets in cases.items():
            for a in argsets:
                r = self.run_probe(name, *a)
                self.assertNotEqual(r.returncode, 0, (name, a))
                self.assertNotIn("DONE", r.stdout, (name, a))

    def test_cbsearch_refuses_non_mu_n_field(self):
        reps = self.dir / "reps.txt"
        # g=1 collapses mu_8 to {1}; 65 is composite; 101 is prime but
        # not 1 mod 8; p=0 used to SIGFPE.
        for a in [(8, 4, 6, 97, 1, reps, 0, 3),
                  (8, 4, 6, 65, 33, reps, 0, 3),
                  (8, 4, 6, 101, 33, reps, 0, 3),
                  (8, 4, 6, 0, 33, reps, 0, 3)]:
            r = self.run_probe("cbsearch", *a)
            self.assertNotEqual(r.returncode, 0, a)
            self.assertNotIn("DONE", r.stdout, a)


if __name__ == "__main__":
    unittest.main()
