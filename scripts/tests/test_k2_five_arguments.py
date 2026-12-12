"""Argument validation for k2_five.c / k2_five2.c / k2_five3.c.

Before the fix, no arguments segfaulted on argv[1], p = 0 died with
SIGFPE, a composite p (561) or a prime p != 1 mod 16 (101, where
mu_16 does not exist in F_p and (p-1)/16 truncates) still printed the
exhaustive-looking summary, the shard wid >= 241 examined zero
configurations and reported "found 0", W = 0 looped forever, and a
negative wid indexed pts[] out of bounds.  The generic pencil slope
1234567 + q*7919 was also used unreduced, so subm(0, s) wrapped for
small p.
"""
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIR = ROOT / "scripts/probes/list_inverse_theorem"
P62 = 4611685941117976577  # documented prime, 1 mod 2^32


class K2FiveArguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bin = {}
        for name in ["k2_five", "k2_five2", "k2_five3"]:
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
        # Single-choice shard (c3 = 240, the all-pencil choice); the
        # full enumeration is far too slow for a unit test.
        for name in ["k2_five2", "k2_five3"]:
            for p in [97, P62]:
                r = self.run_probe(name, p, 240, 241)
                self.assertEqual(r.returncode, 0, (name, p, r.stderr))
                self.assertIn("configurations examined 1, "
                              "5-list configurations found 0", r.stdout)

    def test_refuses_bad_field(self):
        for name in ["k2_five", "k2_five2", "k2_five3"]:
            for args in [(), (0,), (561,), (101,), ("97x",), (-97,),
                         (97, 0, 1, "extra")]:
                if name == "k2_five" and len(args) > 1:
                    args = args[:1] + ("extra",)
                r = self.run_probe(name, *args)
                self.assertNotEqual(r.returncode, 0, (name, args))
                self.assertNotIn("configurations examined", r.stdout,
                                 (name, args))

    def test_refuses_bad_shard(self):
        for name in ["k2_five2", "k2_five3"]:
            for args in [(97, 241, 241), (97, 5, 5), (97, 0, 0),
                         (97, -1, 4), (97, 0, -2), (97, "1x", 4)]:
                r = self.run_probe(name, *args)
                self.assertNotEqual(r.returncode, 0, (name, args))
                self.assertNotIn("configurations examined", r.stdout,
                                 (name, args))


if __name__ == "__main__":
    unittest.main()
