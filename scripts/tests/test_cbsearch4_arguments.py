"""Argument and repfile validation for cbsearch4.c.

Before the fix, an inverted or negative repfile range, an inverted
a2 range, a malformed repfile line (silently dropped, shifting chunk
indices), a mask with bits at or above n, extra arguments, and
trailing junk in numeric arguments all printed ``DONE`` as if the
search were complete; shapes with D > 8 were skipped silently.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/probes/cubic_benefit_char0/cbsearch4.c"
# Element of exact order 8 modulo P = 2013265921.
G8 = 420899707


class Cbsearch4Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        cls.bin = str(cls.dir / "cbsearch4")
        subprocess.run(["cc", "-O2", "-o", cls.bin, str(SRC)],
                       check=True, capture_output=True, text=True)
        (cls.dir / "reps.txt").write_text("7\nb\nd\n")
        (cls.dir / "reps_bad.txt").write_text("7\nzz\nb\n")
        (cls.dir / "reps_big.txt").write_text("103\n")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, *args):
        return subprocess.run([self.bin, *map(str, args)],
                              capture_output=True, text=True, timeout=120)

    def test_valid_run(self):
        r = self.run_probe(8, 4, 6, G8, self.dir / "reps.txt", 0, 3)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("DONE leaves=60 hits=0", r.stdout)

    def test_refuses_bad_ranges(self):
        reps = self.dir / "reps.txt"
        for args in [(8, 4, 6, G8, reps, 3, 0), (8, 4, 6, G8, reps, -5, -1),
                     (8, 4, 6, G8, reps, 0, 3, 5, 2)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("DONE", r.stdout, args)

    def test_refuses_malformed_repfile(self):
        for name in ["reps_bad.txt", "reps_big.txt"]:
            r = self.run_probe(8, 4, 6, G8, self.dir / name, 0, 3)
            self.assertNotEqual(r.returncode, 0, name)
            self.assertNotIn("DONE", r.stdout, name)

    def test_refuses_malformed_arguments(self):
        reps = self.dir / "reps.txt"
        for args in [("8x", 4, 6, G8, reps, 0, 3),
                     (8, -1, 6, G8, reps, 0, 3),
                     (65, 4, 6, G8, reps, 0, 3),
                     (8, 4, 6, 1, reps, 0, 3),
                     (8, 4, 6, G8, reps, 0, 3, 0, 99, "extra")]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("DONE", r.stdout, args)


if __name__ == "__main__":
    unittest.main()
