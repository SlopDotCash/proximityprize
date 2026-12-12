"""Regression tests for the W10 complement-reformulation iff fuzz probe.

The probe's part 3 built its complement polynomials with sympy's prod(),
whose int-1 start silently coerced the products to ZZ, so the "complete
n=16 check" tested the wrong polynomials: it reported 4 spurious mismatches
at p=17 (and a realizable count of 56 instead of the true 584) and exited 1,
looking like a refutation of the candidate iff. The fix builds the products
from the domain's unit (poly_product), as factor_pairs() already does.
"""
import importlib.util
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "probes"))

SYMPY_AVAILABLE = importlib.util.find_spec("sympy") is not None


@unittest.skipUnless(SYMPY_AVAILABLE, "sympy is required by the W10 fuzz probe")
class W10ReformIffFuzzTest(unittest.TestCase):
    def test_complement_products_stay_in_gf_and_multiply_to_xn_minus_1(self):
        import probe_w10_reform_iff_fuzz as probe
        from sympy import GF, Poly, symbols

        x = symbols("x")
        dom = GF(17)
        roots = [pow(3, j, 17) for j in range(16)]
        P = probe.poly_product([Poly(x - roots[j], x, domain=dom) for j in range(10)], dom)
        Q = probe.poly_product([Poly(x - roots[j], x, domain=dom) for j in range(10, 16)], dom)
        self.assertEqual(P.domain, dom)
        self.assertEqual(Q.domain, dom)
        self.assertTrue((P * Q - Poly(x**16 - 1, x, domain=dom)).is_zero)

    def test_part3_complete_n16_check_passes(self):
        # With the prod() bug this returned False (4 spurious mismatches at
        # p=17); with the fix the complete check passes at both primes.
        import probe_w10_reform_iff_fuzz as probe

        self.assertTrue(probe.part3())


if __name__ == "__main__":
    unittest.main()
