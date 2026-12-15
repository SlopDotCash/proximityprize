"""Exact integer allocations for the second-prime MCA center layer argument.

The interpolation and geometric inequalities are proved in mca-center-layers.md
and its references. All assertions below are finite arithmetic comparisons.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb

from probe_mca_uncovered import (
    N,
    P,
    auxiliary,
    charges,
    conditioned,
    derivative,
    determinant,
    union,
    up,
)

ERRORS = 535950000
T = N - ERRORS
D = N // 4 - 1
K = 65000
R = 170
COMPANION = 270
ORDER = 7
Y = 199
A = 14
BUDGET = 2 * N


def cubic(q):
    return comb(max(0, q) + 1, 3)


def centered(C, h, r, u, O, L, H, old):
    """Optimize k by the affine surplus, recheck by the original monomial sums."""
    W = r * T - h * u * D
    v = (W - 1) // D
    assert 0 <= H <= D and v >= r >= h * u
    M = comb(r + 1, 2)
    rows = N * M - h * C * (M - comb(r - u + 1, 2)) + comb(h, 2) * D * u**2
    gap = (v + 1) * W - comb(v + 1, 2) * D - rows
    bill = comb(v + 1, 2) * W - v * (v + 1) * (2 * v + 1) * D // 6
    m, rem = divmod(h * C, N - O)
    best, choice = old, None
    for k in range(v + 1):
        step = gap - comb(k + 1, 2) * H
        if step <= 0:
            break
        saving = (N - O - rem) * cubic(r - k - u * m) + rem * cubic(r - k - u * (m + 1))
        price = (
            bill
            + comb(k + 1, 2) * W
            - comb(k + 1, 3) * D
            - k * comb(k + 1, 2) * H
            - k * (rows - O * M)
            - O * cubic(r)
            - saving
        )
        s = max(v, price // step)
        if s < best:
            best, choice = s, k
    if choice is None:
        return old
    k = choice
    columns = sum(
        (best + 1 - max(i, k)) * (W - i * D - max(k - i, 0) * H) for i in range(v + 1)
    )
    uncovered = sum((best + 1 - i) * (r - i) for i in range(r))

    def layers(q):
        return sum((best + 1 - max(i, k)) * (q - i) for i in range(q))

    # The affine surplus above merely proposes a board. For proof, interpolate
    # a quadratic majorant in the number w of core marks and check both ends.
    F = [layers(r - u * w) for w in range(h + 1)]
    assert all(
        f == (best + 1 - k) * comb(r - u * w + 1, 2) - cubic(r - u * w - k)
        for w, f in enumerate(F)
    )
    i = min(h - 2, m)
    diff = F[i + 1] - F[i]
    den = comb(h - i, 2)
    c = F[h] - F[i] - (h - i) * diff
    a = (F[i] - i * diff) * den + c * comb(i + 1, 2)
    b = diff * den - c * i
    assert den > 0 and c >= 0
    assert all(a + b * w + c * comb(w, 2) >= f * den for w, f in enumerate(F))
    for o in (L, O):
        assert (columns - o * uncovered) * den > (N - o) * a + h * C * b + comb(
            h, 2
        ) * D * c
    return best


def bands(j, C, O):
    """Partition all possible actual uncovered counts. The last band includes zero."""
    if 3 <= j <= 50:
        den = j * (j - 1)

        def covered(i, z):
            return up(2 * i * j * C - den * (D - z), i * (i + 1))

        i = max(range(1, j), key=lambda i: covered(i, 0))
        assert N - O == covered(i, 0)
        stops = (
            [3, 7, 11, 16, 22, 30, 40, 50, 60, 80, 130, 250]
            if j == 3
            else [5, 9, 11, 13, 15, 17, 20, 25, 35, 50]
        )
        limits = [N - covered(i, z * 100000) + 1 for z in stops]
        limits += [
            z * 1000000 for z in ([165, 100, 52] if j == 3 else [110, 85, 65, 50, 38])
        ]
        for L in limits:
            if 1 <= L <= O:
                H = ((N - L) * i * (i + 1) - 2 * i * j * C + den * D) // den
                assert covered(i, H + 1) > N - L
                yield O, L, H
                O = L - 1
    assert O >= 0
    yield O, 0, None


def bias_candidate(L, cutoff, r, u):
    W = r * T + u * (L - cutoff)
    v = (W - 1) // D
    gap = (
        (v + 1) * W
        - D * comb(v + 1, 2)
        - (N - L) * comb(r + 1, 2)
        - L * comb(r + u + 1, 2)
    )
    bill = (
        W * comb(v + 1, 2)
        - v * (v + 1) * (2 * v + 1) * D // 6
        - (N - L) * cubic(r)
        - L * cubic(r + u)
    )
    return (max(v, r + u, bill // gap) if gap > 0 else 10**12, v, r, u)


@lru_cache(None)
def biases(L):
    if L == 0:
        return []
    out = []
    for percent in [22, 32, 38, 42, 45, 47, 48]:
        cutoff = L * percent // 100

        def best_drop(r, cutoff=cutoff):
            # Integer rounding for the search only. The winning board is checked directly.
            den = L * (T - L + cutoff)
            num = r * ((L - cutoff) * (N - L) - den)
            u = max(1, (2 * num + den) // (2 * den))
            return min(
                bias_candidate(L, cutoff, r, z) for z in range(max(1, u - 1), u + 2)
            )

        s, v, r, u = min(
            (best_drop(r) for r in range(3, 240, 3)),
            key=lambda row: row[0] + 240 * row[1],
        )
        if s < 100000:
            assert auxiliary(T, D, L, cutoff, r, u) == (s, v)
            assert v >= r + u and 0 < cutoff < L
            out.append((cutoff, s, v))
    return out


@lru_cache(None)
def cuts(C, h):
    out = []
    for r in [
        163,
        158,
        154,
        151,
        149,
        148,
        147,
        146,
        145,
        144,
        143,
        142,
        141,
        139,
        136,
        130,
    ]:
        W = r * T - h * D
        v = (W - 1) // D
        if (v + 1) * W - D * comb(v + 1, 2) <= N * comb(r + 1, 2) - h * C * r + comb(
            h, 2
        ) * D:
            continue
        s, b = conditioned(T, D, C, h, r, 1)
        assert v == b
        out.append((r, s, v))
    return out


@lru_cache(None)
def terms(C, h, r, v):
    out = defaultdict(list)
    for b, slope, offset in charges(
        T, D, r, h, C, N - (C if h >= 2 else D), ORDER, A, Y, v
    ):
        if b <= A:
            w = min(b * T, r * T - h * D) - 1
            slope = 3 * b * (2 * w - b * D) + N
            assert offset == 0
        out[b].append((slope, offset))
    assert all(len(out[b]) == (1 if b <= A else 2) for b in range(2, v + 1))
    return out


def ranges(boards, b, S, alpha, beta):
    """Check smaller weights whenever the corresponding resultant is affordable."""
    lo = b
    for index, (r, _, v) in enumerate(boards):
        if index:
            assert v * lo + boards[index][1] * b <= alpha * lo + beta * b
            assert v < alpha
            if b > v:
                return  # Resultant covers the entire remaining range.
        hi = S
        if index + 1 < len(boards):
            _, s2, v2 = boards[index + 1]
            hi = min(S, up((s2 - beta) * b, alpha - v2) - 1)
        if hi >= lo:
            yield lo, hi, r, v
            lo = hi + 1
        if lo > S:
            return
    assert lo > S


def check_band(C, j, full, O, L, H, stats):
    h = min(j, 40)
    s, v = conditioned(T, D, C, h, R, 1)
    S, B = conditioned(T, D, C, h, COMPANION, 2)
    if H is not None:
        S = centered(C, h, COMPANION, 2, O, L, H, S)
        s = max(S, centered(C, h, R, 1, O, L, H, s))
    assert s >= S >= B >= v and P > max(2 * R * T * max(v, S), 2 * v * S, S * S)
    J = min(j * (ERRORS + 1), N + (j - 1) * O - (0 if full or j < 3 else O // 2))
    room = BUDGET - J - (s - S) * (B - v)
    base = 300000 if j < 3 else 140000 if j == 3 else 80000 if j < 8 else K
    beta = max(base, K, Y, s - S)
    alpha = (room - beta * v) // S
    assert alpha >= max(25, 4 * v + A, B + v)
    bill = J + (s - S) * (B - v) + alpha * S + beta * v
    assert (
        bill
        == max(
            J + (s - m) * (B - b) + (v - b) * (S - m) + alpha * m + beta * b
            for m in (0, S)
            for b in (0, v)
        )
        <= BUDGET
    )
    boards = [(R, s, v), *cuts(C, h)]
    aux = biases(L)
    if j >= 3:
        den = j * (j - 1)
        g = max(
            N
            - O
            - ERRORS
            - D
            - ((N - O) * i * (i + 1) - 2 * i * j * C + den * D) // den
            for i in range(1, j)
        )
        assert g > 0
    if j <= 3:
        flat = list(determinant(T, D, C, j, S, 26))
    for b in range(2, v + 1):
        for lo, hi, r, value in ranges(boards, b, S, alpha, beta):
            stats["ranges"] += 1
            for H1, E1 in terms(C, h, r, value)[b]:
                if j < 3 or (j == 3 and b <= 35):
                    for ml, mh, ga, Bc, Cc, weight in flat:
                        if ml > hi or mh < lo:
                            continue
                        rebate = 2 * ga if b > A and weight * D >= ga else 0
                        slope = (Bc - rebate) * b + Cc + weight * H1
                        for m in (max(ml, lo), min(mh, hi)):
                            assert slope * m + weight * E1 <= ga * (
                                alpha * m + beta * b
                            ), (j, O, b, m, r)
                            stats["determinant"] += 1
                else:
                    # Skip a cutoff whenever divisibility is possible anywhere in the range.
                    last = plane = value_cost = 0
                    for cutoff, ss, vv in aux:
                        if b <= vv and lo <= ss:
                            continue
                        assert last < cutoff
                        plane += (cutoff - last) * vv
                        value_cost += (cutoff - last) * ss
                        last = cutoff
                    price = min(D, g + last)
                    slope = H1 + plane + (4 if b <= A else 2) * b * price
                    offset = E1 + value_cost * b
                    for m in (lo, hi):
                        assert slope * m + offset <= price * (alpha * m + beta * b), (
                            j,
                            O,
                            b,
                            m,
                            r,
                        )
                        stats["transverse"] += 1
    return bill, j, O, L, alpha, beta, s, S, v, B


def replay(full):
    C = T - 1 - (0 if full else ERRORS // K)
    assert C > D and 3 * C > N + 2 * D and 6 * (T - D) >= N and C * C > N * D
    S0, B0 = conditioned(T, D, C, 0, COMPANION, 2)
    assert S0 <= K
    stats = Counter()
    peak = ()
    for j in range(3 if full else 0, B0 + 1):
        U = union(j, C, D)
        if U > N:
            continue
        stats["heads"] += 1
        top = N - U
        for O, L, H in bands(j, C, top):
            assert O == top and 0 <= L <= O
            top = L - 1
            stats["bands"] += 1
            peak = max(peak, check_band(C, j, full, O, L, H, stats))
        assert top == -1
    print("full", full, "unconditioned", S0, B0, dict(stats), "peak", peak, flush=True)
    return peak[0]


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert P // 2**128 == BUDGET
    assert derivative(T, D, ORDER, Y) == (A, 13410, 585920915)
    full, ordinary = replay(True), replay(False)
    assert (full, ordinary) == (2147483644, 2147483638)
    print("upper bound", max(full, ordinary), "floor", ERRORS + 1)
