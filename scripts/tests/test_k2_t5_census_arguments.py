"""Argument validation for k2_t5_census.c / k2_t5_census_par.c.

Before the fix, no arguments segfaulted on argv[1]; L = 2 (outside
the header's L in {6,7} completeness domain) enumerated candidate
subsets essentially forever; t values whose unserved-pair count U
breaks the L - 2U >= 2 normalisation still ran as a "complete
census"; and in the parallel version NW = 0 died with SIGFPE while
WID >= NW examined zero configurations and printed the census
summary with feasible 0.  A composite or non-1-mod-16 p also ran.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIR = ROOT / "scripts/probes/list_inverse_theorem"


class K2T5CensusArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = {}
        for name in ["k2_t5_census", "k2_t5_census_par"]:
            out = str(Path(cls.tmp.name) / name)
            subprocess.run(["cc", "-O2", "-Wall", "-Wextra", "-o", out,
                            str(DIR / f"{name}.c")],
                           check=True, capture_output=True, text=True)
            cls.bin[name] = out

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, name, *args):
        return subprocess.run([self.bin[name], *map(str, args)],
                              capture_output=True, text=True, timeout=60)

    def test_valid_shard(self):
        # Last-candidate shard at p = 97 (305 candidates): 4 candidate
        # configurations, none feasible.  A full census is far too
        # slow for a unit test.
        r = self.run_probe("k2_t5_census_par", 97, 6, 5, 300, 1000)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("candidate configurations 4, feasible 0", r.stderr)

    def test_refuses_out_of_domain(self):
        for name in ["k2_t5_census", "k2_t5_census_par"]:
            for args in [(), (97,), (0, 6), (561, 6), (101, 6),
                         (97, 2), (97, 8), (97, 17), (97, 6, 4),
                         (97, 7, 4), (97, 6, 17), (97, 6, 0),
                         ("97x", 6), (97, "6x")]:
                r = self.run_probe(name, *args)
                self.assertNotEqual(r.returncode, 0, (name, args))
                self.assertNotIn("candidate configurations", r.stderr,
                                 (name, args))

    def test_refuses_bad_shard(self):
        for args in [(97, 6, 5, 3, 3), (97, 6, 5, 0, 0),
                     (97, 6, 5, -1, 4), (97, 6, 5, 0, -2),
                     (97, 6, 5, 400, 1000), (97, 6, 5, 0, 1, "extra")]:
            r = self.run_probe("k2_t5_census_par", *args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertNotIn("candidate configurations", r.stderr, args)


if __name__ == "__main__":
    unittest.main()
