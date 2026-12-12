"""Regression tests for the depth-9 Wick refutation (run #109, PR #973).

`probe_bgk_depth9_wick_ratio.py` reports the depth-9 Wick law
`E_9 <= 17!! * n^9` (the "single concrete open inequality" of
`_BGKDepthNineThreshold.lean`, issue #466) VIOLATED at small scale, worst
total ratio 5290.4 at (p, n) = (193, 32). These tests pin WHY, in exact
integer arithmetic plus a deterministic replay of the probe:

* the violation is ENTIRELY the b=0 term: E_9 >= n^18/p (eta_0 = n), and
  n^18/p alone already exceeds 17!!*n^9 at every probed (p, n) with n >= 16;
* at the literal prize numbers (|G| = 2^30, q <= 2^159) the Wick hypothesis
  is impossible: n^18 = 2^540 while q*(17!!*n^9) <= 34459425*2^429, a gap
  of 2^111/34459425 ~ 7.53e25 -- so the hypothesis of
  `depthNine_wick_closes` can never hold there (the theorem stays valid as
  a conditional; its hypothesis is what dies);
* the off-zero form the moment method actually consumes,
  (q*E_9 - n^18)/q <= 17!!*n^9, is NOT refuted: its ratio stays <= 0.0062
  at every probed scale.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'probes'))
import probe_bgk_depth9_wick_ratio as wick

DF17 = 34459425  # 17!!

# (p, n, recorded total ratio, recorded off-zero ratio) -- run #109, replayed
# via the probe itself and cross-checked against an independent numpy-FFT
# computation to 4 decimals.
CASES = [
    (97, 8, 0.0405, 0.000336),
    (193, 16, 10.3329, 0.000168),
    (257, 16, 7.7658, 0.006213),
    (641, 16, 3.1152, 0.004135),
    (769, 16, 2.5963, 0.003033),
    (257, 32, 3972.9116, 0.002215),
    (193, 32, 5290.3508, 0.000002),
    (769, 32, 1327.7474, 0.000027),
]


class Depth9WickRefutation(unittest.TestCase):
    def test_b0_term_alone_exceeds_wick_at_257_32(self):
        # q*E_9 >= n^18 (the b=0 term eta_0 = n); n^18 > q*(17!!*n^9) forces
        # E_9 > 17!!*n^9 with no further input. Exact integers.
        p, n = 257, 32
        self.assertGreater(n ** 18, p * DF17 * n ** 9)

    def test_b0_term_alone_exceeds_wick_at_all_n16_and_n32_cases(self):
        # Every probed (p, n) with n >= 16: the b=0 term alone kills Wick.
        # (97, 8) is the one exception -- n^9 < 17!!*p there -- so the total
        # ratio 0.0405 stays below 1, as recorded.
        for p, n in [(193, 16), (257, 16), (641, 16), (769, 16),
                     (257, 32), (193, 32), (769, 32)]:
            with self.subTest(p=p, n=n):
                self.assertGreater(n ** 18, p * DF17 * n ** 9)
        self.assertLess(8 ** 18, 97 * DF17 * 8 ** 9)

    def test_prize_scale_wick_hypothesis_impossible(self):
        # Literal prize numbers: |G| = 2^30, q <= 2^159. The b=0 floor
        # q*E_9 >= n^18 = 2^540 exceeds the hypothesis-implied ceiling
        # q*(17!!*n^9) <= 2^159 * 34459425 * 2^270 by 2^111/34459425 ~ 7.53e25.
        n, q = 2 ** 30, 2 ** 159
        self.assertGreater(n ** 18, q * DF17 * n ** 9)
        self.assertGreater(2 ** 111, DF17)
        self.assertLess(q * DF17 * n ** 9, 2 ** 455)
        self.assertEqual(n ** 18, 2 ** 540)

    def test_total_and_offzero_ratios_match_recorded_small_scale(self):
        # Deterministic replay of the probe's own computation at all eight
        # recorded cases: totals match the verdict table to 0.1%, and the
        # off-zero ratios stay below 0.01 (recorded worst 0.006213) -- the
        # corrected off-zero form survives small scale with wide margin.
        for p, n, total, off0 in CASES:
            with self.subTest(p=p, n=n):
                Er, wick_bound, ratio = wick.depth_energy_ratio(p, n)
                self.assertAlmostEqual(ratio, total, delta=0.001 * total)
                off = (Er - float(n) ** 18 / p) / wick_bound
                self.assertAlmostEqual(off, off0, delta=0.0005)
                self.assertLess(off, 0.01)


if __name__ == "__main__":
    unittest.main()
