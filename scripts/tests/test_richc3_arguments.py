"""Argument validation for richc3.c.

Before the fix, e = -1 printed an empty exhaustive-looking
"MAX TRUE LIST among rich (raw >= 5): 0", e = 20 wrote thr[e] out of
bounds (thr has S+2 = 18 slots) and died, p = 0 died with SIGFPE,
and composite / non-1-mod-16 p, rho_top <= 0, trailing junk, and
extra arguments were all accepted.  The documented runs are e = 7
and e = 11 modulo a 61/62-bit prime = 1 mod 2^32.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/probes/list_inverse_theorem/richc3.c"


class Richc3Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = str(Path(cls.tmp.name) / "richc3")
        subprocess.run(["cc", "-O2", "-Wall", "-Wextra", "-o", cls.bin,
                        str(SRC)],
                       check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, *args):
        return subprocess.run([self.bin, *map(str, args)],
                              capture_output=True, text=True, timeout=60)

    def test_valid_run(self):
        r = self.run_probe(2, 3, 97)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("MAX TRUE LIST among rich (raw >= 3): 8", r.stdout)

    def test_refuses_out_of_domain(self):
        for args in [(), (2, 3), (-1, 5, 97), (0, 5, 97), (1, 5, 97),
                     (16, 5, 97), (20, 5, 97), (2, 0, 97), (2, -3, 97),
                     (2, 3, 0), (2, 3, 561), (2, 3, 101),
                     ("2x", 3, 97), (2, 3, 97, "extra")]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("MAX TRUE LIST", r.stdout, args)


if __name__ == "__main__":
    unittest.main()
