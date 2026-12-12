"""Argument validation for probe_successor_four_head_census.cpp.

The census splits work with ``mod res`` and works in F_p for a prime p.
Before the fix, ``mod = 0`` divided by zero, a residue outside
``[0, mod)`` printed an empty census (0 families, largest count 0) as
if exhaustive, a composite modulus was accepted, and trailing junk in
numeric arguments was silently accepted by atoi/strtoull.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "scripts/probes/probe_successor_four_head_census.cpp"


class SuccessorFourHeadArguments(unittest.TestCase):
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
                              capture_output=True, text=True, timeout=300)

    def test_valid_shard_runs(self):
        # A single-set shard of the documented h = 4, p = 97 census
        # (3003 sets contain site 0), so the test stays fast.
        r = self.run_probe(4, 97, 8, 3003, 0)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("h = 4, p = 97:", r.stdout)
        self.assertIn("over the budget 16", r.stdout)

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
                     (3, 97, 8), (6, 97, 8), (4, 97, 8, 12)]:
            r = self.run_probe(*args)
            self.assertNotEqual(r.returncode, 0, args)
            self.assertEqual(r.stdout, "", args)


if __name__ == "__main__":
    unittest.main()
