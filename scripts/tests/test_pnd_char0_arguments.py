"""Argument validation for pnd_char0.c.

Before the fix, no argument segfaulted; n=12 (not a power of two, so the
reduction modulo X^{n/2}+1 is not the cyclotomic basis reduction the
header claims) still printed an exact-looking P_nd; mode=7 silently ran
the float path; and trailing junk / extra arguments were accepted.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/probes/list_inverse_theorem/pnd_char0.c"


class PndChar0Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = str(Path(cls.tmp.name) / "pnd_char0")
        subprocess.run(["cc", "-O2", "-o", cls.bin, str(SRC), "-lm"],
                       check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, *args):
        return subprocess.run([self.bin, *map(str, args)],
                              capture_output=True, text=True, timeout=120)

    def test_valid_runs(self):
        for mode in (0, 1):
            r = self.run_probe(8, mode)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("n=8 mode=%d" % mode, r.stdout)
            self.assertIn("P_nd = 3", r.stdout)
            self.assertIn("histogram of cycle counts: 2:60 3:24", r.stdout)

    def test_refuses_non_power_of_two_and_overflow(self):
        for args in [(12, 0), (6, 0), (2, 0), (0, 0), (-8, 0), (4096, 0)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("P_nd", r.stdout, args)

    def test_refuses_malformed_arguments(self):
        for args in [(), (16, 7), (16, -1), ("16x", 0), (16, "0x"),
                     (16, 0, "extra")]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("P_nd", r.stdout, args)


if __name__ == "__main__":
    unittest.main()
