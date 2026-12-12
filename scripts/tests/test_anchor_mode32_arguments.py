"""Argument-validation tests for the one-anchor mode probe ``anchor_mode32.c``.

The census is exact only for a prime ``p == 1 (mod 32)``: then
``g**((p-1)/32)`` can be a primitive 32nd root of unity and the factors are
``1 - zeta**a`` on ``mu_32``.  For any other modulus the integer division
truncates, ``zeta`` has the wrong order (or, for tiny ``p``, the search for it
never terminates), and the probe still prints a confident mode/histogram for
a set that is not ``mu_32``.  Missing arguments dereference ``argv`` past its
end.  Every such invocation must be refused before any enumeration.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SOURCE = (
    Path(__file__).resolve().parents[1]
    / "probes" / "list_inverse_theorem" / "anchor_mode32.c"
)


def find_c_compiler() -> str | None:
    for candidate in [os.environ.get("CC"), "cc", "gcc", "clang"]:
        if candidate and shutil.which(candidate):
            return candidate
    return None


class AnchorMode32Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cc = find_c_compiler()
        if not cc:
            raise unittest.SkipTest("C compiler (cc, gcc, or clang) not available")
        cls.tmp = tempfile.TemporaryDirectory(prefix="anchor-mode32-test-")
        cls.exe = Path(cls.tmp.name) / "anchor_mode32"
        subprocess.run(
            [cc, "-O2", "-std=c11", str(SOURCE), "-o", str(cls.exe)],
            check=True, capture_output=True, text=True, timeout=120,
        )

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def assert_refused(self, *args):
        result = subprocess.run(
            [str(self.exe), *args], capture_output=True, text=True, timeout=15,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")

    def test_missing_or_malformed_arguments_refused(self):
        for args in [(), ("97",), ("97", "0", "extra"), ("abc", "0"),
                     ("97x", "0"), ("97", "0x"), ("-97", "0")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_modulus_must_be_prime_1_mod_32(self):
        # 101 is prime but 5 (mod 32); 65 and 129 are 1 (mod 32) but
        # composite; 2 makes the primitive-root search spin forever.
        for p in ("101", "65", "129", "2", "1", "0"):
            with self.subTest(p=p):
                self.assert_refused(p, "0")

    def test_exponent_sum_range_refused(self):
        for r in ("32", "-1", "100"):
            with self.subTest(r=r):
                self.assert_refused("97", r)


if __name__ == "__main__":
    unittest.main()
