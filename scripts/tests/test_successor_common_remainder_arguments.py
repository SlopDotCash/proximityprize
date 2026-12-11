"""Argument validation for probe_successor_common_remainder.cpp.

The census splits work with ``mod res`` and works in F_p for a prime p.
Before the fix, ``mod = 0`` divided by zero, a residue outside
``[0, mod)`` printed an empty census as if exhaustive, a composite
modulus with an element of exact order 4h (1649 = 17*97, g = 105)
printed garbage counts, and trailing junk in numeric arguments was
silently accepted by atoi/strtoull.
"""
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/probes/probe_successor_common_remainder.cpp"


class SuccessorCommonRemainderArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = str(Path(cls.tmp.name) / "probe")
        subprocess.run(["c++", "-O2", "-o", cls.bin, str(SRC)],
                       check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_probe(self, *args):
        return subprocess.run([self.bin, *map(str, args)],
                              capture_output=True, text=True, timeout=120)

    def test_valid_run_matches_documented_pair_count(self):
        # h = 4: 5460 (S3, S0) pairs, as in the documented reference runs.
        r = self.run_probe(4, 97, 8)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("5460 (S3, S0) pairs", r.stdout)
        self.assertIn("0 configurations", r.stdout)

    def test_valid_shard(self):
        r = self.run_probe(4, 97, 8, 12, 0)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("pairs", r.stdout)

    def test_refuses_bad_shards(self):
        for args in [(4, 97, 8, 0, 0), (4, 97, 8, 12, 12),
                     (4, 97, 8, 12, -1), (4, 97, 8, -3, 0)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertEqual(r.stdout, "", args)

    def test_refuses_nonprime_or_degenerate_field(self):
        for args in [(4, 0, 8), (4, 1, 1), (4, 1649, 105),
                     (4, 97, 1), (4, 97, 97), (4, 97, -8)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertEqual(r.stdout, "", args)

    def test_refuses_malformed_arguments(self):
        for args in [(), (4, 97), ("4x", 97, 8), (4, "97abc", 8),
                     (2, 97, 8), (17, 97, 8), (4, 97, 8, 12)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertEqual(r.stdout, "", args)


if __name__ == "__main__":
    unittest.main()
