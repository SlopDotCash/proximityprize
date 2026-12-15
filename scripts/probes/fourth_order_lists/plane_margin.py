"""Exact plane-group refinements for coupled incidence. Run with Python and NumPy.

The two starting ranks per rate are from coupled-incidence.md. Supply the path
of an existing full_planes.cpp executable to regenerate them too. No saved
block outputs, maximizing choices or quotient losses are used.
"""

import argparse
import os
import json
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path

import numpy as np

if __package__:
    from . import coupled_incidence as ci
    from . import full_planes as fp
    from . import graded_primary as gp
    from . import test_coupled_incidence as control
else:
    import coupled_incidence as ci
    import full_planes as fp
    import graded_primary as gp
    import test_coupled_incidence as control

N = 2**30
# Primary rank, original auxiliary rank, target agreements, expected improvement.
PROFILES = (
    (17685913755502089, 22062865650432683601, 724493538, 95581829335),
    (52638986006690597, 81529962451774407591, 476146020, 642606335623),
    (334290166596813304, 142578061077408952375, 313667728, 8065877109043),
    (541467661842871322, 251401596398537735661, 207652661, 28607746785782),
)


def count_table(limit, weights):
    """Number of nonnegative exponent tuples of weighted sum strictly below i."""
    f = np.ones(limit + 1, dtype=np.int64)
    f[0] = 0
    for w in weights:
        for j in range(w):
            np.cumsum(f[j::w], out=f[j::w])
    return f


def at(f, i):
    return f[np.maximum(i, 0)]


class PlaneMargins:
    def __init__(self, W, c):
        assert 0 <= c <= W <= 10600
        assert 32 * comb(4 * W + 12, 4) < 2**63
        self.W, self.c = W, c
        self.tables = {}
        for weights in ((1, 2, 3, 4), (2, 3, 4), (1, 1, 2, 3), (4, 5, 10, 15)):
            beta = 2 * weights[-2] - weights[-1]
            self.tables[weights] = (
                count_table(4 * W + 8, weights),
                count_table(4 * W + 8, (*weights[:-1], beta)),
            )
        self.G = count_table(4 * W + 8, (1, 2, 3))
        self.H = count_table(4 * W + 8, (1, 1, 2))
        self.low = count_table(4 * W + 8, (1, 2, 3, 4))
        self.cap = count_table(4 * W + 8, (1, 1, 2, 3))
        self.high = count_table(4 * W + 8, (1, 2, 3, 1))
        # Collect the eight subsets of {1,2,3} by cardinality.
        idx = np.arange(W + 2)
        self.pop = []
        for h, offsets in enumerate(((0,), (1, 2, 3), (3, 4, 5), (6,)), 1):
            f = count_table(W + 1, (1, 2, 3, h))
            self.pop.append(sum(at(f, idx - j) for j in offsets))
        self.top = self.population(idx, W + 1)

    def population(self, x, L):
        """Population from x1 >= x with sum < L, x4 <= c, no x1 upper cap."""

        def unbounded(b, r):
            return sum(
                (-1) ** i * at(f, r - (i + 1) * b) for i, f in enumerate(self.pop)
            )

        h = self.c + 1
        return unbounded(x, L) - unbounded(np.maximum(0, x - h), L - 4 * h)

    def K(self, weights, L, Q, H):
        """Equation (8) of coupled-incidence.md, including the strict cutoffs."""
        f, g = self.tables[weights]
        a, b = weights[-2:]
        beta = 2 * a - b
        return (
            at(f, L)
            - at(f, L - b * Q)
            - at(g, L - a * H + beta * (Q - 1))
            + at(g, L - a * H - beta)
        )

    def adaptive(self, A, B, M, Y, S, Q, H):
        """Earlier short-tail saving, using exact transition indices for minima."""
        g, p, u = 4 * A - M, 3 * A + self.c - M, self.W - B
        best = np.zeros_like(Y)
        d = np.maximum(0, Y - S)
        for scale in (1, 3, 4, 5, 6, 8, 12):
            R = np.minimum(Y, scale * d)
            n = R - d
            cols = self.K((1, 2, 3, 4), R, Q, H)
            T = self.tables[(2, 3, 4)][0][R]
            gi = np.searchsorted(self.G, T, side="right") - 1
            hi = np.searchsorted(self.H, T, side="right") - 1
            for guess in ((n + u - g + 4) // 5, (7 * (n + u) - 10 * p + 30) // 37):
                left = np.clip(guess, 0, n)
                right = n - left
                x = np.clip((gi - g + 3) // 4, 0, left)
                b = np.clip((hi - p + 2) // 3, 0, left)
                v = np.clip(gi - u, 0, right)
                lo = at(self.low, 4 * x + g - 3) - at(self.low, g - 3) + (left - x) * T
                cap = at(self.cap, 3 * b + p - 2) - at(self.cap, p - 2) + (left - b) * T
                up = at(self.high, v + u) - at(self.high, u) + (right - v) * T
                best = np.maximum(best, cols - np.minimum(lo, cap) - up)
        return best

    def grouped(self, L, U, M, T):
        """Costs for two halves and their sixteen subintervals simultaneously."""
        mid = (L + U) // 2
        edges = np.vstack(
            [L + (mid - L) * j // 8 for j in range(8)]
            + [mid + (U - mid) * j // 8 for j in range(9)]
        )
        pop = self.top[edges] - self.population(edges, M)
        assert (pop[:-1] >= pop[1:]).all()

        def cost(step):
            return np.minimum(
                -np.diff(pop[::step], axis=0), np.diff(edges[::step], axis=0) * T
            ).sum(axis=0)

        return cost(8), cost(1)

    def savings(self, m, t, y):
        """Compute the old and refined savings for each supplied block."""
        W, c = self.W, self.c
        M = m + y - t
        assert ((1 <= M) & (M <= W) & (M <= 4 * t) & (1 <= y) & (y <= W)).all()
        z = W + 1 - M
        Q, H = np.minimum(z, c + 1), z + c
        A = np.maximum((M + 3) // 4, (M - c + 2) // 3)
        B = np.minimum(t, W)
        S = np.maximum(0, B - A + 1)
        Y = np.minimum(y, (4 * t - M) // 4 + 1)
        old = self.adaptive(A, B, M, Y, S, Q, H)
        new = old.copy()
        penalty = self.K((4, 5, 10, 15), 4 * y - 4 - 4 * t + M, Q, H) + self.K(
            (1, 1, 2, 3), y - t - 1, Q, H
        )
        d = np.maximum(1, y - S)
        choices = np.sort(
            np.vstack(
                [np.minimum(y, a * d) for a in (1, 2, 3, 4, 5, 6, 8, 12)]
                + [y * a // 8 for a in range(1, 9)]
            ),
            axis=0,
        )
        prev = np.zeros_like(d)
        for R in choices:
            cols = self.K((1, 2, 3, 4), R, Q, H) - penalty
            mask = (R > prev) & (R >= d) & (cols > old)
            prev = R
            ids = np.flatnonzero(mask)
            if not len(ids):
                continue
            n = (S + R - y)[ids]
            T = self.K((2, 3, 4), R[ids], Q[ids], H[ids])
            g, p, u = 4 * A[ids] - M[ids], 3 * A[ids] + c - M[ids], W - B[ids]
            splits = np.sort(
                np.clip(
                    np.vstack(
                        [
                            (n + u - g + 4) // 5,
                            (7 * (n + u) - 10 * p + 30) // 37,
                            n // 5,
                            n // 4,
                            n // 3,
                            n // 2,
                        ]
                    ),
                    0,
                    n,
                ),
                axis=0,
            )
            previous = -1
            for left in splits:
                fresh = (left != previous) & (cols[ids] > old[ids])
                previous = left
                ix = ids[fresh]
                if not len(ix):
                    continue
                a, b = A[ix], B[ix] + 1
                low = self.grouped(a, a + left[fresh], M[ix], T[fresh])
                high = self.grouped(b - (n - left)[fresh], b, M[ix], T[fresh])
                for best, x, z in zip((old, new), low, high):
                    best[ix] = np.maximum(best[ix], cols[ix] - x - z)
        assert (new >= old).all()
        return old, new


def verify_margin(board, rate, counter=None):
    # PlaneBoard.save records the exact row boundaries used by FullPlaneBoard.
    board.rows = []
    ci.fi.ap.Slab.make(board)
    m, W, c = board.m, board.W, board.c
    rows = [
        (t, b - 1 - 32 * j)
        for t, a, b in board.rows
        if rate == 2 or t % 8 == 0
        for j in (0, 1, 2, 4, 8, 16, 32, 64)
        if b - 1 - 32 * j >= a
    ]
    assert len(rows) == len(set(rows))
    t, y = np.asarray(rows, dtype=np.int64).T
    # Empty bands contribute zero to both counters.
    keep = m + y - t <= 4 * t
    old, new = PlaneMargins(W, c).savings(m, t[keep], y[keep])
    if counter is not None:
        raw = fp.savings(counter, m, W, c, [(t, y, y + 1) for t, y in rows], 1)
        full = np.zeros_like(t)
        full[keep] = old
        assert [a + b for a, b, _, _ in raw] == full.tolist()
    return len(rows), int(np.count_nonzero(new > old)), sum(map(int, new - old))


class Certificate(ci.Certificate):
    """Keep the original charge and cutoff routines and refine only the local rank."""

    def __init__(self, index, counter):
        self.index = index
        self.den = 2 ** (index + 1)
        self.k = N // self.den
        self.D = self.k - 1
        _, (m, W, v, _, _), self.aux, _, _ = ci.fi.PROFILES[index]
        l, b, self.one, self.two = ci.PARAMETERS[index]
        if self.den == 16:
            l = 66
            self.one = (42, 39, 36, 33, 29, 24, 18, 10)
            self.two = (22, 15, 8)
            self.envelope, _ = gp.proper_bound(v, W, l)
            assert self.envelope == Fraction(2092712878435, 288)
        self.primary = m, W, v, l, b
        self.cuts = ci.cuts_for(self.one, self.two)
        r4, R, _, gain = PROFILES[index]
        if counter is not None:
            previous = ci.Certificate(index, counter, 8, 32)
            assert (previous.first.r, previous.board.r) == (r4, R)
        # Recompute the primary source count and degree moment independently
        # of any stored L, and check the contact inequality at evaluation.
        primary = ci.FullPlaneBoard(m, W, v, W // 4)
        z = primary.count(v, W, W // 4)
        p = v * z - sum(primary.count(t, W, W // 4) for t in range(v))
        self.L = (self.D * p + N * r4) // (z - 1) + 1
        assert self.D * v < self.L and self.L * z > self.D * p + N * r4 + self.L
        assert 4 <= l <= m and l**3 <= 108 * (l - 3) ** 2
        assert (
            b >= 10 and 2 * v // l >= 2 and 10 * (v // l) + b * (W // l) >= 10 + 4 * b
        )
        assert (
            max(
                l * (10 * v + b * W),
                2 * W + v + 1,
                2 * self.aux[1] + self.aux[2] + 1,
                N,
            )
            < ci.fi.hm.tq.base.BLS
        )
        self.board = ci.FullPlaneBoard(*self.aux)
        self.selected, self.improved, delta = verify_margin(
            self.board, self.den, counter
        )
        assert delta == gain
        self.board.r = R - delta
        self.moments = lru_cache(maxsize=2)(self.moments)

    def certify(self):
        A = PROFILES[self.index][2]

        def evaluate(a):
            return (
                gp.evaluate(self, a, self.envelope)
                if self.den == 16
                else self.evaluate(a)
            )

        row = evaluate(A)
        prev = evaluate(A - 1)
        assert row["valid"] and row["total_charge_ceiling"] < row["budget"]
        assert prev["critical_cut"]["margin"] < 0
        row.update(
            selected=self.selected,
            improved=self.improved,
            auxiliary_rank=self.board.r,
            previous_cut=prev["critical_cut"],
        )
        return row


def controls():
    """Small block comparisons and a direct matrix rank over F_65537."""
    blocks = improved = 0
    for m, W, c in (
        (4, 8, 0),
        (9, 10, 1),
        (13, 15, 3),
        (18, 19, 4),
        (24, 20, 2),
        (35, 40, 5),
        (50, 60, 8),
    ):
        pairs = [
            (t, y) for t in range(m + W) for y in range(1, W + 1) if 1 <= m + y - t <= W
        ]
        blocks += len(pairs)
        t, y = np.asarray(pairs, dtype=np.int64).T
        keep = m + y - t <= 4 * t
        old, new = PlaneMargins(W, c).savings(m, t[keep], y[keep])
        improved += int(np.count_nonzero(new > old))
    assert (blocks, improved) == (6288, 190)
    t, W, M, c, y = 14, 40, 35, 5, 14
    es = control.tail(t, W, M, c, y)
    ps = control.points(t, W, M, c)
    old, new = PlaneMargins(W, c).savings(M + t - y, np.array([t]), np.array([y]))
    rank = control.rank([[control.monomial(pt, e) for e in es] for pt in ps])
    assert (len(es), len(ps), rank, old[0], new[0]) == (126, 306, 105, 2, 12)
    savings = []
    for s in range(6):
        tail = [e for e in es if e[0] >= s]
        T = len({e[1:] for e in tail})
        for start in range(10, 16 - s):
            pop = [
                sum(p[0] == x for p in ps)
                for x in range(10, 15)
                if x not in range(start, start + s)
            ]
            if (s, start) == (2, 12):
                assert (len(tail), T, pop) == (54, 25, [1, 13, 146])
            savings.append(max(0, len(tail) - sum(min(p, T) for p in pop)))
    assert max(savings) == 15 and sum(savings) == 93 > len(es) - rank


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--counter", type=Path, help="Existing full_planes.cpp executable"
    )
    parser.add_argument(
        "--rates", type=int, nargs="+", choices=(2, 4, 8, 16), default=(2, 4, 8, 16)
    )
    args = parser.parse_args()
    if len(set(args.rates)) != len(args.rates):
        parser.error("--rates must not repeat a rate")
    if args.counter is not None and (not args.counter.is_file()
                                     or not os.access(args.counter, os.X_OK)):
        parser.error(f"--counter is not an executable file: {args.counter}")
    if args.counter is not None:
        # Pass the executable checked above even when its name has no slash.
        args.counter = args.counter.resolve()
    controls()
    for rate in args.rates:
        result = Certificate(rate.bit_length() - 2, args.counter).certify()
        print(json.dumps(result), flush=True)
