#!/usr/bin/env python3
"""Independent population counts and failed comparisons for mca-sixteenth-interval.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools
import random
from math import comb

import probe_mca_sixteenth_interval as v


def alt(H, V, W, L, U, moment=False):
    V = min(V, H)
    if min(V, W, L, U) < 0:
        return 0

    def F(q):
        # Sum over j>=q and t>=j of (t-j+1)(H+1-t) times 1 or t
        if q > V:
            return 0
        x = V - q + 3
        y = (H + 1 - V) * comb(x, 3) + comb(x, 4)
        return y if not moment else q * y + 3 * ((H + 1 - V) * comb(x, 4) + comb(x, 5))

    def layer(r):
        lo = max(0, 2 * r - W, r - V)
        hi = min(r // 2, L)
        if hi < lo:
            return 0
        # t starts at r-l, invalid i start at W-r+1 for every l
        q = W - r + 1
        return F(r - hi) - F(r - lo + 1) - (hi - lo + 1) * (F(q) - F(q + 1))

    ans = 0
    for e in range(2):
        n = (U - e) // 2 + 1
        # r=2p+e. Split at all crossings, including truncation of F.
        lines = [(0, 0), (4, 2 * e - W), (2, e - V), (1, 0), (0, L)]
        cuts = {0, n}
        for a, b in lines:
            for c, d in lines:
                if a > c:
                    p = (d - b) // (a - c)
                    cuts.update(j for j in (p, p + 1) if 0 < j < n)
        p = (W + 1 - V - e) // 2
        cuts.update(j for j in (p, p + 1) if 0 < j < n)
        cuts = sorted(cuts)
        for x, y in itertools.pairwise(cuts):
            w = y - x
            values = [layer(2 * i + e) for i in range(x, min(y, x + 6))]
            if w <= 6:
                ans += sum(values)
            else:
                # Reverse differences, extrapolating from the last of six samples.
                ans += sum(values)
                for j in range(6):
                    ans += values[-1] * comb(w - 6 + j, j + 1)
                    values = [b - a for a, b in itertools.pairwise(values)]
    return ans


def small():
    rng = random.Random(771)
    for _ in range(250):
        H, V, W, L, U = (rng.randrange(i) for i in (90, 80, 70, 20, 50))
        n = j = 0
        for l in range(min(W // 3, L, U // 2) + 1):
            for b in range(min(U - 2 * l, (W - 3 * l) // 2) + 1):
                for t in range(l + b, min(H, V) + 1):
                    z = (H + 1 - t) * (1 + min(W - 3 * l - 2 * b, t - l - b))
                    n += z
                    j += z * t
        assert n == alt(H, V, W, L, U) == v.count(H, V, W, L, U)
        assert j == alt(H, V, W, L, U, True)
    for _ in range(50):
        W = rng.randrange(3, 16)
        L = rng.randrange(W // 3 + 1)
        U = rng.randrange(W + 1)
        m = rng.randrange(1, 16)
        H = W + m + rng.randrange(12)
        R = 0
        for l in range(L + 1):
            for j in range(min(U - 2 * l, (W - 3 * l) // 2) + 1):
                for i in range(W - 3 * l - 2 * j + 1):
                    for u in range(m):
                        e = W - i - 2 * j - 3 * l
                        f = L - l
                        a = U - j - 2 * l
                        B = min(2 * a, a + f, j + a)
                        G = min(
                            3 * u,
                            2 * u + f,
                            3 * e,
                            2 * e + f,
                            e + i + j,
                            e + i + f,
                            (6 * e + 3 * i) // 4,
                            (4 * e + 2 * i + f) // 3,
                            u + B,
                            e + B,
                            (2 * e + i + B) // 2,
                        )
                        R += (H + 1 - i - j - l - u) * max(m - u - G, 0)
        assert R == v.rankj(m, W, L, H, U)
    print("250 small population and moment comparisons, 50 small local rank comparisons passed")


def check():
    small()
    cases = set()
    strips = set()
    for key, ((m, W, H, L), corners) in v.profiles.items():
        U = W * (49 if key in ("mid", "peel") else 47) // 100
        V = (m * v.A - 1) // v.D
        cases.add((H, V, W, L, U))
        for x, y, w, t, *opt in corners:
            a, eta = opt + [1, v.A - v.D][len(opt) :]
            j = 1
            while True:
                q = (
                    H - j * x,
                    min(V - j * y, (m * v.A - 1 - j * t * v.D - (j - 1) * eta) // v.D),
                    W - j * w,
                    L - j * a,
                    U - 2 * a * j,
                )
                if min(q) < 0:
                    break
                strips.add(q)
                j += 1
    for name, row in v.rows.items():
        for z in {7: [4], 8: [4, 5], 9: [0]}[row[0]]:
            w, l, r, x, y, _lo, _hi, m, W, L, V, H, _i, _b, U = v.params(name, z)
            if z == 0:
                U = W
            cases.add((H, V, W, L, U))
            for h in (l, r):
                for d in range(x, y + 1):
                    cases.add((H - h, V - d, W - w, L - 2, U - z))
    for q in sorted(strips):
        assert alt(*q) == v.count(*q), q
    print(len(strips), "different strip caps passed")
    for H, V, W, L, U in sorted(cases):
        q = (H, V, W, L, U)
        assert (alt(*q), alt(*q, True)) == v.popz(W, L, V, H, U), q
    print(len(cases), "distinct source populations and moments passed")


def diagnostics():
    rankj, popz, n, D, A = v.rankj, v.popz, v.n, v.D, v.A
    m, W, L, H, V = 76, 88, 20, 5580, 242
    N, J = popz(W, L, V, H, W)
    S = m * A * N - D * J - n * rankj(m, W, L, H, W)
    print(
        "Old primary without U, new A", S, "old normalized surplus", (S // (m * N)) + 214209000 - A
    )
    assert S < 0 and S // (m * N) + 214209000 - A == 934
    m, W, L, H, V, U, i, b = 50000, 55300, 11350, 300000000, 159500, 25991, 1745, 6
    N, J = popz(W, L, V, H, U)
    A = 213800000
    for h in (3, 1350):
        costs = []
        for g in range((m + i - 1) // i + b + 1):
            q = m + i * (b - g)
            costs.append(rankj(q, W, L, H, U) - rankj(q - g, W - 8, L - 2, H - h, U - 4))
        for d in (3, 17, 18):
            P, K = popz(W - 8, L - 2, V - d, H - h, U - 4)
            B = N - P
            for t in (max(17, d) * D, 19 * D):
                F = B * (m * A + i * ((b - 1) * A + D - t)) + P * t - D * (J - K) - n * max(costs)
                print("VII", h, d, t, costs.index(max(costs)), F)
                if d != 17:
                    assert F > 0
                if (h, d, t) == (3, 17, 17 * D):
                    assert costs.index(max(costs)) == 7 and F == -42951161773842574788545883992194


if __name__ == "__main__":
    check()
    diagnostics()
