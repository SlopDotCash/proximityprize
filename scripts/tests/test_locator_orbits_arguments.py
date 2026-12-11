"""Argument validation for the mu32 / mu64-prefix locator-orbit probes.

Before the fix both parsed arguments with atoi: "1x" ran the full census
as degree/workers 1, extra arguments were silently ignored, and an
out-of-range workers value went straight to thread creation.  A census
launched with a mistyped argument therefore still printed DONE for a
different search than the one requested.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    "mu32": ROOT / "scripts/probes/probe_rate_quarter_mu32_locator_orbits.cpp",
    "mu64": ROOT / "scripts/probes/probe_rate_quarter_mu64_prefix_locator_orbits.cpp",
}


class LocatorOrbitsArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = {}
        for name, src in SOURCES.items():
            out = str(Path(cls.tmp.name) / name)
            subprocess.run(["c++", "-O2", "-std=c++17", "-pthread",
                            "-o", out, str(src)],
                           check=True, capture_output=True, text=True)
            cls.bin[name] = out

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, name, *args):
        return subprocess.run([self.bin[name], *map(str, args)],
                              capture_output=True, text=True, timeout=240)

    def test_valid_mu32_run(self):
        r = self.run_probe("mu32", 1, 1)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("DONE degree=1 affine_orbits=1 "
                      "disjoint_pairs_tested=31 f97_hits=930 "
                      "three_prime_hits=930", r.stdout)

    def test_valid_mu64_run(self):
        r = self.run_probe("mu64", 2, "8421")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("DONE shape=8421 structured_sets=145600 "
                      "affine_galois_orbits=247 "
                      "disjoint_structured_pairs_tested=6174000 "
                      "f193_hits=0 three_prime_hits=0", r.stdout)

    def test_refuses_malformed_arguments(self):
        cases = {
            "mu32": [("1x", 1), (1, "1x"), (1, 1, "extra"), (11, 1),
                     (0, 1), (1, 0), (1, 99999),
                     ("99999999999999999999", 1)],
            "mu64": [("1x", "8421"), (1, "8421", "extra"), (0, "8421"),
                     (99999, "8421"), (1, "bogus")],
        }
        for name, argsets in cases.items():
            for a in argsets:
                r = self.run_probe(name, *a)
                self.assertNotEqual(r.returncode, 0, (name, a))
                self.assertNotIn("DONE", r.stdout, (name, a))


if __name__ == "__main__":
    unittest.main()
