"""Boundary tests for the orbit-representative probe ``reps.c``.

The probe documents ``n <= 32``; the full subset ``a == n == 32`` is inside
that range, but ``(1u << a) - 1`` shifts a 32-bit value by 32 there, which is
undefined behaviour and in practice prints the empty mask ``0`` instead of
``ffffffff`` -- a silently wrong representative list.  Out-of-range or
malformed arguments must likewise be refused rather than enumerated.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SOURCE = (
    Path(__file__).resolve().parents[1]
    / "probes" / "cubic_benefit_char0" / "reps.c"
)


def find_c_compiler() -> str | None:
    for candidate in [os.environ.get("CC"), "cc", "gcc", "clang"]:
        if candidate and shutil.which(candidate):
            return candidate
    return None


class RepsOrbitRepresentatives(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cc = find_c_compiler()
        if not cc:
            raise unittest.SkipTest("C compiler (cc, gcc, or clang) not available")
        cls.tmp = tempfile.TemporaryDirectory(prefix="reps-test-")
        cls.exe = Path(cls.tmp.name) / "reps"
        subprocess.run(
            [cc, "-O2", "-std=c11", str(SOURCE), "-o", str(cls.exe)],
            check=True, capture_output=True, text=True, timeout=120,
        )

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_reps(self, *args):
        return subprocess.run(
            [str(self.exe), *args], capture_output=True, text=True, timeout=30,
        )

    def test_full_subset_at_n_32(self):
        result = self.run_reps("32", "32")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "ffffffff\n")
        self.assertIn("reps=1", result.stderr)

    def test_empty_and_small_cases(self):
        self.assertEqual(self.run_reps("32", "0").stdout, "0\n")
        result = self.run_reps("4", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "3\n5\n")

    def test_invalid_arguments_refused(self):
        for args in [(), ("32",), ("33", "1"), ("32", "33"), ("4", "-1"),
                     ("0", "0"), ("4", "2", "extra"), ("x", "2"), ("4", "2x")]:
            with self.subTest(args=args):
                result = self.run_reps(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
