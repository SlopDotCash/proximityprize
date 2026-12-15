"""Plane order statistics and simultaneous exponent caps, using exact integers.

See docs/research/proximity-gap/plane-cap.md. Run with Python 3 and NumPy.
"""

import argparse
import os
import json
from pathlib import Path

import numpy as np

if __package__:
    from . import plane_margin as pm
else:
    import plane_margin as pm


# A, improved auxiliary rank, number of improved blocks.
PROFILES = (
    (724493494, 22062862200325073220, 15083),
    (476146007, 81529956447361130160, 8903),
    (313667699, 142578021388890532924, 11496),
    (207650793, 251396107935830997475, 635503),
)


class TwoGroups(pm.PlaneMargins):
    """The original full_planes.cpp two-group cost, without the finer subgroups."""

    def grouped(self, L, U, M, T):
        edges = np.vstack((L, (L + U) // 2, U))
        pop = self.top[edges] - self.population(edges, M)
        cost = np.minimum(-np.diff(pop, axis=0), np.diff(edges, axis=0) * T).sum(axis=0)
        return cost, cost


def blocks(board, rate):
    js = (0, 1, 2, 4, 8, 16, 32, 64)
    dense = rate == 16
    t, y, sparse = np.array(
        [
            (t, b - 1 - 32 * j, int(j in js and (rate == 2 or t % 8 == 0)))
            for t, a, b in board.rows
            if dense or rate == 2 or t % 8 == 0
            for j in (range(65) if dense else js)
            if b - 1 - 32 * j >= a
        ],
        dtype=np.int64,
    ).T
    M = board.m + y - t
    order = np.lexsort((t, M))
    assert not ((np.diff(t[order]) == 0) & (np.diff(M[order]) == 0)).any()
    return t[order], y[order], sparse[order].astype(bool)


def previous(board, t, y, dense):
    """Dense blocks start at the coupled-incidence rank, sparse at plane-margin."""
    calc = (TwoGroups if dense else pm.PlaneMargins)(board.W, board.c)
    out = np.zeros_like(t)
    for i in range(0, len(t), 24000):
        ix = np.arange(i, min(i + 24000, len(t)))
        ix = ix[board.m + y[ix] - t[ix] <= 4 * t[ix]]
        if len(ix):
            out[ix] = calc.savings(board.m, t[ix], y[ix])[0 if dense else 1]
    return out


class SortedPlanes:
    """Exact capped sums of the smallest populations, with a variable right endpoint."""

    def __init__(self, calc, bands):
        self.W = W = calc.W
        self.M = bands[:, None]
        x = np.arange(W + 2)
        total = calc.top - calc.population(x, self.M)
        N = -np.diff(total, axis=1)
        assert (N >= 0).all()
        self.sum = total[:, :1] - total
        peak = N.argmax(axis=1)[:, None]
        # Check this property for each band actually used. It is not assumed
        # of general interpolation boards.
        slope = np.diff(N, axis=1)
        assert np.where(x[:W] < peak, slope >= 0, slope <= 0).all()
        order = np.argsort(N, axis=1, kind="stable")
        self.sorted = np.take_along_axis(N, order, axis=1)
        self.left = np.zeros_like(total)
        self.left[:, 1:] = np.cumsum(order <= peak, axis=1)

    def caps(self, calc, m, sharpen):
        """For fixed M and R=y-s all three caps are independent of t."""
        W, c, M = self.W, calc.c, self.M
        R = np.arange(W + 1)
        z = W + 1 - M
        Q, H = np.minimum(z, c + 1), z + c
        penalty = calc.K((4, 5, 10, 15), 5 * M - 4 * m - 4, Q, H)
        tr = calc.K((2, 3, 4), R, Q, H)
        if sharpen:
            D = m - M + R - (m + 5) // 5 + 1
            U = 4 * m - 5 * M + 4 * R + 1
            for weights, L in (((1, 1, 1), D), ((3, 2, 1), U)):
                valid = L <= 4 * W + 8
                bound = calc.K(weights, np.where(valid, L, 0), Q, H)
                tr = np.where(valid, np.minimum(tr, bound), tr)
        else:
            penalty = penalty + calc.K((1, 1, 2, 3), M - m - 1, Q, H)
        assert (tr >= 0).all() and (penalty >= 0).all()
        self.tr = tr
        self.cols = calc.K((1, 2, 3, 4), R, Q, H) - penalty
        small = np.array(
            [np.searchsorted(row, T, side="right") for row, T in zip(self.sorted, tr)]
        )
        self.left_cap = np.take_along_axis(self.left, small, axis=1)
        self.right_cap = small - self.left_cap

    def score(self, i, B, y, R):
        """Keep h planes. Include the zero planes below the lower endpoint."""
        h = B + 1 - y + R
        nleft = np.minimum(h, self.left[i, h + self.W - B])
        # Only the planes with N <= T are charged their actual population.
        a = np.minimum(nleft, self.left_cap[i, R])
        b = np.minimum(h - nleft, np.maximum(0, self.right_cap[i, R] - (self.W - B)))
        cost = (
            self.sum[i, a]
            + self.sum[i, B + 1]
            - self.sum[i, B + 1 - b]
            + (h - a - b) * self.tr[i, R]
        )
        return self.cols[i, R] - cost

    def search(self, i, t, y, A, adaptive):
        """Evaluate the fixed grid first, then improve by strict local steps."""
        B = np.minimum(t, self.W)
        lo = np.maximum(1, y - np.maximum(0, B - A + 1))
        best = adaptive.copy()
        where = np.full_like(y, -1)

        def test(R, indices):
            valid = (lo[indices] <= R) & (R <= y[indices])
            q = indices[valid]
            R = R[valid]
            score = self.score(i[q], B[q], y[q], R)
            take = score > best[q]
            best[q[take]] = score[take]
            where[q[take]] = R[take]

        grid = np.sort(
            np.vstack(
                [np.minimum(y, a * lo) for a in (1, 2, 3, 4, 5, 6, 8, 12)]
                + [j * y // 32 for j in range(1, 33)]
            ),
            axis=0,
        )
        indices = np.arange(len(y))
        for R in grid:
            test(R, indices)
        steps = np.maximum(1, y // 16)
        while steps.any():
            active = np.flatnonzero((where >= 0) & (steps > 0))
            for _ in range(8):
                if not len(active):
                    break
                before = where[active]
                test(before - steps[active], active)
                test(before + steps[active], active)
                active = active[where[active] != before]
            steps //= 2
        return best


class CapBoard(pm.PlaneMargins):
    def __init__(self, W, c):
        super().__init__(W, c)
        for weights in ((1, 1, 1), (3, 2, 1)):
            b = 2 * weights[1] - weights[2]
            self.tables[weights] = (
                pm.count_table(4 * W + 8, weights),
                pm.count_table(4 * W + 8, (*weights[:-1], b)),
            )

    def evaluate(self, m, t, y, sparse, dense):
        W, c = self.W, self.c
        M = m + y - t
        assert ((1 <= M) & (M <= W) & (1 <= y) & (y <= W)).all()
        assert (M[1:] >= M[:-1]).all()
        base = np.zeros_like(t)
        cap = np.zeros_like(t)
        bands = np.unique(M)
        for start in range(0, len(bands), 128):
            part = bands[start : start + 128]
            ix = np.arange(
                np.searchsorted(M, part[0]), np.searchsorted(M, part[-1] + 1)
            )
            ix = ix[M[ix] <= 4 * t[ix]]
            if not len(ix):
                continue
            u, v, r = M[ix], t[ix], y[ix]
            idx = np.searchsorted(part, u)
            A = np.maximum((u + 3) // 4, (u - c + 2) // 3)
            B = np.minimum(v, W)
            Y = np.minimum(r, (4 * v - u) // 4 + 1)
            S = np.maximum(0, B - A + 1)
            z = W + 1 - u
            adaptive = self.adaptive(A, B, u, Y, S, np.minimum(z, c + 1), z + c)
            planes = SortedPlanes(self, part)
            if dense:
                planes.caps(self, m, False)
                base[ix] = planes.search(idx, v, r, A, adaptive)
            keep = sparse[ix]
            if keep.any():
                planes.caps(self, m, True)
                cap[ix[keep]] = planes.search(
                    idx[keep], v[keep], r[keep], A[keep], adaptive[keep]
                )
            del planes
        return base, np.maximum(base, cap)


def certify(index, counter=None):
    A, expected, count = PROFILES[index]
    prior = pm.Certificate(index, counter)
    board = prior.board
    dense = prior.den == 16
    t, y, sparse = blocks(board, prior.den)
    assert np.count_nonzero(sparse) == prior.selected
    old = previous(board, t, y, dense)
    base, new = CapBoard(board.W, board.c).evaluate(board.m, t, y, sparse, dense)
    assert (new >= old).all() and np.count_nonzero(new > old) == count
    gain = sum(map(int, new - old))
    if dense:
        assert len(t) == 1006815
        assert sum(map(int, new - base)) == 76049360953224
        # All sparse blocks are already present. Start at the original rank.
        board.r = pm.PROFILES[index][1] - gain
    else:
        board.r -= gain
    assert board.r == expected

    def evaluate(a):
        return pm.gp.evaluate(prior, a, prior.envelope) if dense else prior.evaluate(a)

    result = evaluate(A)
    prev = evaluate(A - 1)
    assert result["valid"] and result["total_charge_ceiling"] < result["budget"]
    assert prev["critical_cut"]["margin"] < 0
    result.update(
        selected=len(t),
        improved=count,
        rank_gain=gain,
        auxiliary_rank=board.r,
        previous_cut=prev["critical_cut"],
    )
    return result


def controls():
    import random
    from collections import Counter

    rng = random.Random(48124)
    checked = improved = explicit = 0
    for m, W, c in (
        (4, 8, 0),
        (9, 10, 1),
        (13, 15, 3),
        (18, 19, 4),
        (24, 20, 2),
        (35, 40, 5),
        (50, 60, 8),
    ):
        rows = sorted(
            (
                (t, y)
                for t in range(m + W)
                for y in range(1, W + 1)
                if 1 <= m + y - t <= W
            ),
            key=lambda p: (p[1] - p[0], p[0]),
        )
        t, y = np.asarray(rows, dtype=np.int64).T
        old = np.zeros_like(t)
        keep = m + y - t <= 4 * t
        calc = CapBoard(W, c)
        old[keep] = calc.savings(m, t[keep], y[keep])[1]
        _, new = calc.evaluate(m, t, y, np.ones_like(t, dtype=bool), False)
        assert (new >= old).all()
        checked += len(rows)
        improved += int(np.count_nonzero(new > old))
        if W <= 20:
            for j in rng.sample(range(len(rows)), 20):
                degree, cut = rows[j]
                M = m + cut - degree
                es = pm.control.tail(degree, W, M, c, cut)
                hist = Counter(p[0] for p in pm.control.points(degree, W, M, c))
                a = max((M + 3) // 4, (M - c + 2) // 3)
                pops = sorted(hist[x] for x in range(a, min(degree, W) + 1))
                best = 0
                for s in range(min(len(pops), cut) + 1):
                    tail = [e for e in es if e[0] >= s]
                    T = len({e[1:] for e in tail})
                    best = max(
                        best, len(tail) - sum(min(x, T) for x in pops[: len(pops) - s])
                    )
                assert 0 <= new[j] <= best
                explicit += 1
    assert (checked, improved, explicit) == (6288, 659, 100)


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
        print(json.dumps(certify(rate.bit_length() - 2, args.counter)), flush=True)
