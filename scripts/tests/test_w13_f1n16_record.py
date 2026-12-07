"""Regression tests for the completed W13 F1 n=16 verification (runs #108/#109).

`probe_w13_wavekernel_trace.py` part_F1_F2 covers four cells
(8, 89), (8, 233), (16, 257), (16, 337), but the full probe never
finished in run #106 (it timed out after the n=8 cells). The two n=16
cells were verified separately in runs #108/#109 -- (16, 257): all rel
errs 4.3e-14; (16, 337): powsum 1.8e-12, tr(B^m) 3.1e-12, tr(N_m)
2.7e-12, tr(K_t) 2.7e-12; F2 triangles identical across p at fixed n --
and the completion is recorded in the probe docstring. These tests pin
the machinery that verification exercised, cheaply:

* the F1 cross-check replays at the (8, 89) cell (~10 s) and asserts
  every relative error stays below the probe's 1e-9 threshold;
* the F2 exact-rational triangles at q=15 are pinned at their m=10
  rows (the largest rows; any recurrence change alters them).
"""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'probes'))
import probe_w13_wavekernel_trace as W

# Exact m=10 rows of the q=15 (n=16) triangles, recorded from the probe.
CHEB_M10 = [(0, Fraction(-1518750, 1)), (2, Fraction(1265625, 1)),
            (4, Fraction(-168750, 1)), (6, Fraction(7875, 1)),
            (8, Fraction(-150, 1)), (10, Fraction(1, 1))]
WAVE_M10 = [(0, Fraction(-759375, 1)), (2, Fraction(759375, 1)),
            (4, Fraction(-118125, 1)), (6, Fraction(6300, 1)),
            (8, Fraction(-135, 1)), (10, Fraction(1, 1))]
NBWALK_M10 = [(0, Fraction(-810000, 1)), (2, Fraction(793125, 1)),
              (4, Fraction(-121500, 1)), (6, Fraction(6405, 1)),
              (8, Fraction(-136, 1)), (10, Fraction(1, 1))]


class W13F1N16Record(unittest.TestCase):
    def test_f1_replays_at_8_89_below_threshold(self):
        # Same computation as part_F1_F2's (8, 89) cell: direct traces
        # vs FFT power sums through the exact-rational triangles.
        n, p, mmax = 8, 89, 10
        mu = W.mu_subgroup(p, n)
        q = n - 1
        trB, powsums, trN_direct, trK_direct = W.hashimoto_traces(p, mu, mmax)
        eta = W.eta_via_fft(p, mu)
        Pj_fft = [float(np.sum(np.real(eta) ** 0))]
        for j in range(1, mmax + 1):
            Pj_fft.append(float(np.sum(np.real(eta) ** j)))
        ps_err = max(abs(Pj_fft[j] - powsums[j]) / max(1.0, abs(powsums[j]))
                   for j in range(mmax + 1))
        s_tri = W.cheb_triangle(q, mmax)
        w_tri = W.wave_triangle(q, mmax)
        n_tri = W.nbwalk_triangle(q, mmax)
        E_und = p * n // 2
        errB = errN = errK = 0.0
        for m in range(1, mmax + 1):
            spec = W.apply_triangle(s_tri[m], Pj_fft) + (E_und - p) * (1 + (-1) ** m)
            errB = max(errB, abs(spec - trB[m - 1]) / max(1.0, abs(trB[m - 1])))
            specN = W.apply_triangle(n_tri[m], Pj_fft)
            errN = max(errN, abs(specN - trN_direct[m - 1]) / max(1.0, abs(trN_direct[m - 1])))
            specK = W.apply_triangle(w_tri[m], Pj_fft)
            errK = max(errK, abs(specK - trK_direct[m]) / max(1.0, abs(trK_direct[m])))
        for err in (ps_err, errB, errN, errK):
            self.assertLess(err, 1e-9)

    def test_f2_triangles_q15_m10_rows(self):
        # Exact rationals, depend only on q: pin the recorded m=10 rows.
        self.assertEqual(sorted(W.cheb_triangle(15, 10)[10].items()), CHEB_M10)
        self.assertEqual(sorted(W.wave_triangle(15, 10)[10].items()), WAVE_M10)
        self.assertEqual(sorted(W.nbwalk_triangle(15, 10)[10].items()), NBWALK_M10)


if __name__ == "__main__":
    unittest.main()
