"""Regression tests for the SYZ28/SYZ29/SYZ32 MCA-badness filters (audit L122, L123, L124).

MCA badness (ArkLib `mcaEvent`) is existential over close witnesses: a scalar is bad iff SOME
close codeword's agreement set is not jointly explained by the pair.  Closeness alone, a first
(joint) close codeword, or a stack-level correlated-agreement set elsewhere must not decide it.
"""
from itertools import combinations
from math import prod
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'probes'))
import probe_syz28_verify_classification as syz28
import probe_syz29_yield_law_accounting as syz29
import probe_syz32_cluster_routing as syz32
import probe_syz53_p_scaling as syz53
from probe_syz52_witness_lift import cores_of, find_witnesses

N, K, S, P = 16, 8, 11, 17
U0 = [0] * 11 + [1, 0, 0, 0, 0]
U1 = [0] * 11 + [4, 12, 9, 1, 4]
NONJOINT_WITNESS = frozenset(list(range(7)) + list(range(11, 16)))


def interpolate(word, nodes, x):
    total = 0
    for t in nodes:
        num = den = 1
        for t2 in nodes:
            if t2 != t:
                num = num * (x - t2) % P
                den = den * (t - t2) % P
        total += word[t] * num * pow(den, P - 2, P)
    return total % P


def brute_close_codewords(word):
    """Window-free complete decoder: interpolate on every k-subset of the whole domain."""
    out = {}
    for nodes in combinations(range(N), K):
        cw = tuple(interpolate(word, nodes, x) for x in range(N))
        agree = frozenset(j for j in range(N) if cw[j] == word[j] % P)
        if len(agree) >= S:
            out[cw] = agree
    return out


class MCAWitnessFilters(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mats = syz28.build_interp_mats(N, K, S, P)

    def line(self, z):
        return [(a + z * b) % P for a, b in zip(U0, U1)]

    def test_fixture_has_joint_and_nonjoint_close_codewords_at_gamma1(self):
        cws = syz28.close_codewords(self.line(1), self.mats, N, K, S, P)
        zero = tuple([0] * N)
        poly = tuple(prod(j - a for a in range(7)) % P for j in range(N))
        self.assertEqual(cws[zero], frozenset(range(11)))
        self.assertEqual(cws[poly], NONJOINT_WITNESS)
        self.assertTrue(syz28.pair_joint_on(cws[zero], U0, U1, K, P))
        self.assertFalse(syz28.pair_joint_on(cws[poly], U0, U1, K, P))

    def test_windowed_decoder_matches_window_free_decoder(self):
        for z in (0, 1, 2, 4):
            word = self.line(z)
            self.assertEqual(syz28.close_codewords(word, self.mats, N, K, S, P),
                             brute_close_codewords(word))

    def test_syz29_keeps_gamma1_bad(self):
        bad = dict(syz29.bad_scalars(U0, U1, N, K, S, P))
        self.assertIn(1, bad)
        self.assertIn(NONJOINT_WITNESS, bad[1])

    def test_syz28_separates_closeness_from_mca_badness(self):
        close, inf_close, bad = syz28.classify_line([0] * N, [1] * N, self.mats, N, K, S, P)
        self.assertEqual(close, list(range(P)))
        self.assertTrue(inf_close)
        self.assertEqual(bad, [])

    def test_syz32_global_correlation_does_not_suppress_scalar_badness(self):
        counts = syz32.lift_counts(U0, U1)
        self.assertTrue(counts['global_corr'])
        self.assertIn(1, counts['mca_bad'])
        self.assertNotIn('inf', counts['mca_bad'])

    def test_syz32_merged_pool_prediction_refuted(self):
        # SYZ32 docstring prediction (REFUTED): the merged D=2 family {C0, cluster}
        # should cap MCA-bad at the merged pencil pool (n-s0)+(n-|Uc|) = 5+4 = 9.
        # Trial 65 of the 4000-trial section-(3) lift test (seed 3) already measures
        # 11 MCA-bad scalars -- independently brute-force-verified -- and the full
        # run measures 15, exactly at the SYZ22 budget n-1 = 15.  Bad scalars are
        # hosted by witness sets straddling the merged pencils' cores, so the merge
        # argument caps nothing at 9.
        u0 = [8, 12, 8, 9, 1, 14, 1, 16, 15, 0, 1, 11, 9, 9, 15, 15]
        u1 = [12, 0, 9, 7, 9, 9, 4, 9, 2, 12, 1, 3, 6, 7, 2, 5]
        counts = syz32.lift_counts(u0, u1)
        self.assertEqual(counts['close'], list(range(17)))
        self.assertEqual(counts['mca_bad'],
                         [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 16])
        self.assertGreater(len(counts['mca_bad']), 9)

    def test_syz53_mu16_large_p_excess_collapses(self):
        # SYZ53 MU16 sweep (run #107, COMPLETE through p = 10177): the MU16
        # (n=16, (4,4,4), t=3) excess (+2 at p=17, +1 at p=97/193, max MCA-bad
        # 17/16 vs pencil ceiling 15) collapses at large p, the same pattern as
        # the MU14 sweep (PR #962).  Replays the deterministic slice -- witness
        # 0, seed 1, 100 trials -- at the two large primes: every sampled stack
        # has exactly 3 MCA-bad scalars, excess 3 - 15 = -12, far below the
        # pencil ceiling.  The strip / delta*=1/3 conjecture survives at n=16
        # too; the MU16 excess is a small-field artifact.  Note d=0 throughout
        # (vs MU14 d=1).
        for p in (1009, 10177):
            mu, wit = find_witnesses(p, 16, 4)
            self.assertEqual(len(wit), 216)
            cores = cores_of(*wit[0][:3], wit[0][3])
            res = syz53.lift_test_exact(mu, 8, 11, p, cores, seed=1,
                                        trials=100, verify=False)
            self.assertEqual(res['d'], 0)
            self.assertEqual(res['maxbad'], 3)
            self.assertEqual(res['dist'], {3: 100})
            self.assertEqual(res['wholefield'], 0)

    def test_incomplete_window_is_rejected(self):
        with self.assertRaises(ValueError):
            syz28.build_interp_mats(32, 16, 22, 97)

    def test_syz53_large_p_excess_collapses(self):
        # SYZ53 MU14 sweep (runs #105/#106, COMPLETE through p = 2**31 - 1): the SYZ52
        # excess (+9 at p=113/197, max MCA-bad 21 vs pencil ceiling 12) collapses at
        # large p.  Replays the deterministic slice -- witness 0, seed 1, 100 trials --
        # at three large primes: every sampled stack has exactly 3 MCA-bad scalars,
        # excess 3 - 12 = -9, far below the pencil ceiling.  The strip / delta*=1/3
        # conjecture survives this test; the SYZ52 excess is a small-field artifact.
        for p in (1009, 10039, 1000133):
            mu, wit = find_witnesses(p, 14, 4)
            self.assertEqual(len(wit), 21)
            cores = cores_of(*wit[0][:3], wit[0][3])
            res = syz53.lift_test_exact(mu, 7, 10, p, cores, seed=1,
                                        trials=100, verify=False)
            self.assertEqual(res['d'], 1)
            self.assertEqual(res['maxbad'], 3)
            self.assertEqual(res['dist'], {3: 100})
            self.assertEqual(res['wholefield'], 0)


if __name__ == '__main__':
    unittest.main()
