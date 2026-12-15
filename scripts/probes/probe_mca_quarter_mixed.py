#!/usr/bin/env python3
"""Exact mixed jet rank, signed comparisons and budget for mca-quarter-mixed.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache
from math import ceil

import probe_mca_quarter_intervals as q
from probe_mca_capped_rank import brion

assert __debug__
D, n = q.D, q.n


@cache
def local(m, W, L, V, H, U, K, M):
    if m <= 0:
        return 0

    def one(bit):
        bounds = [(0, W), (0, W), (0, (L - bit) // 2), (0, m - 1), (1, m), (0, H)]
        base = [
            ((1, 2, 6, 0, 0, 0), W - 3 * bit),
            ((1, 1, 2, 1, 0, 1), H - bit),
            ((0, 0, 0, 1, 1, 0), m),
            ((0, 1, 4, 0, 0, 0), U - 2 * bit),
            ((0, 1, 2, 0, 0, 0), K - bit),
            ((0, 2, 6, 0, 0, 0), M - 3 * bit),
        ]
        if V is not None:
            base.append(((1, 1, 2, 1, 0, 0), V - bit))
        s = (0, 0, 0, 0, 1)
        e = (W - 3 * bit, -1, -2, -6, 0)
        f = (L - bit, 0, 0, -2, 0)
        i = (0, 1, 0, 0, 0)
        j = (0, 0, 1, 0, 0)
        a = (U - 2 * bit, 0, -1, -4, 0)
        b = (K - bit, 0, -1, -2, 0)
        c = (M - 3 * bit, 0, -2, -6, 0)
        d = ((M - 3 * bit) // 2, 0, -1, -3, 0)
        sub = []

        def add(t, *expr):
            q0, *coeff = map(sum, zip(*expr))
            sub.append((tuple(-d for d in coeff) + (t, 0), q0))

        add(1, e, i, j)
        for p in [s, e]:
            add(1, p, p, p)
            add(1, p, p, f)
            if p != s:
                add(4, *([p] * 6 + [i] * 3))
                add(3, p, p, p, p, i, i, f)
                add(1, p, i, f)

            def upper(r, *rest, p=p):
                add(r, *([p] * r), *rest)
                if p != s:
                    add(2 * r, *([e, e, i] * r), *rest)

            for x, y in [(a, a), (a, f), (j, a), (b, b), (b, f), (d, d), (d, f)]:
                upper(1, x, y)
            upper(3, c, c, j, j)
            upper(2, c, j, f)
        return brion(bounds, base, sub)

    return one(0) + one(1)


@cache
def sizes(W, L, V, H, U, K, M):
    def source(t):
        bounds = [(0, W), (0, W), (0, L), (0, V), (1, t), (0, H)]
        base = [
            ((1, 2, 3, 0, 0, 0), W),
            ((1, 1, 1, 1, 0, 1), H),
            ((1, 1, 1, 1, 1, 0), t),
            ((0, 1, 2, 0, 0, 0), U),
            ((0, 1, 1, 0, 0, 0), K),
            ((0, 2, 3, 0, 0, 0), M),
            ((1, 1, 1, 1, 0, 0), V),
        ]
        return brion(bounds, base, [])

    x = source(V + 1)
    N = source(V + 2) - x
    return N, (V + 1) * N - x


k = D + 1
A = 485643202
W, L, U, K, V, M = 853600, 246000, 492000, 405000, 1765000, 831400
m, H, I = 1000000, 125000000000, 46230
lo, hi = 165, 214
uniform = [*q.uniform]
uniform[4] = (
    *uniform[4][:-1],
    [(241, 9, 3, 9), (235, 2, 4, 4), (224, 7, 4, 7), (222, 8, 4, 8), (215, 9, 4, 9)],
)
rows = [
    (w, dl, du, hl, hi if hu == 212 else hu, l, r, x, y, z, u, v, i, b)
    for w, dl, du, hl, hu, l, r, x, y, z, u, v, i, b in q.rows
]
rows[2] = (*rows[2][:-2], 645, 6)
rows[5] = (4, 11, 11, lo, hi, 11, 14, W, L, H, U, V, I, 6)
rows[6] = rows[5]


def fee(row):
    assert row == rows[5] == rows[6]
    a, b, c = hi - 1, 10, 2
    x, y, z = H + a * L, V + b * L, W + L
    Z = (
        3 * c * c * (2 * b - c) * x
        + 6 * c * c * (a - b) * y
        + (6 * c * (2 * a * b - b * b) - 9 * a * c * c + F(7, 2) * c**3) * z
    )
    assert a * (k + 4) >= n - A + 1
    print("caps,price", (x, y, z), ceil(Z / 4) * (k + 4) ** 3)
    return ceil(Z / 4) * (k + 4) ** 3


def critical(sizes=sizes, local=local):
    assert (
        H - hi > max(m + 6 * I + W, V)
        and 0 < (m + 6 * I) * A - I * (14 * D + A - D) < q.P
    )
    for h in (lo, hi):

        def cap(r, v, h=h):
            return (
                W - 4 * r,
                L - r,
                V - 11 * r if v else None,
                H - h * r,
                U - 2 * r,
                K - r,
                M - 3 * r,
            )

        N, J = sizes(*cap(0, True))
        P, Q = sizes(*cap(1, True))
        B = N - P
        print("h,nj,njprime", h, N, J, P, Q, flush=True)
        assert P > I * B > 0
        # The worst weighted degree is 11D, since eta=A-D on the entire interval.
        assert 11 * D >= D + 3 * A
        vals = []
        for g in range(6 + ceil(F(m, I)) + 1):
            t = m + (6 - g) * I
            R = local(t, *cap(0, False))
            S = local(t - g, *cap(1, False))
            assert R >= S >= 0
            z = R - S
            T = B * (m * A + I * (5 * A - 10 * D)) + P * 11 * D - D * (J - Q) - n * z
            vals.append((T // (m * B), g, T))
            assert T > 0
            if (h, g) == (214, 6):
                assert T == 2091666366800750718135698852855310
                assert T < B * (m + 5 * I)
            print("local", h, g, R, S, vals[-1][0], flush=True)
        print("closest", sorted(vals)[:4], flush=True)
        assert R == S == 0 and min(vals)[2] > 0


# Verify sum by rectangular t cut at each positive triple
def pop(w, l, v, h, u, c):
    out = 0
    for ell in range(min(l, w // 3, c // 3, u // 2, v) + 1):
        for j in range(
            min(u - 2 * ell, (c - 3 * ell) // 2, (w - 3 * ell) // 2, v - ell) + 1
        ):
            i = min(w - 2 * j - 3 * ell, v - j - ell)
            # s >=0; t0=i+j+ell. count (h+1-t) for t>=t0
            a = v + 1 - j - ell
            b = 2 * h + 2 - v - j - ell
            out += (
                (i + 1) * a * b
                - (a + b) * i * (i + 1) // 2
                + i * (i + 1) * (2 * i + 1) // 6
            ) // 2
    return out


def rest():

    for idx, mix in [(0, 49), (2, 112)]:
        name, order, w, l, h, u, ts = uniform[idx]
        v = (order * A - 1) // D
        N, J = sizes(w, l, v, h, u, w, mix)
        assert N == pop(w, l, v, h, u, mix)
        R = local(order, w, l, None, h, u, w, mix)
        S = N * order * A - D * J - n * R
        losses = []
        for x, y, z, t in ts:
            cost = 0
            for j in range(1, min(h // x, w // z, l, u // 2, mix // 3) + 1):
                v1 = min(
                    v - j * y, (order * A - 1 - j * t * D - (j - 1) * (A - D)) // D
                )
                if v1 < 0:
                    break
                cost += (A - D) * pop(
                    w - j * z, l - j, v1, h - j * x, u - 2 * j, mix - 3 * j
                )
            losses.append(cost)
        print(
            name,
            "v M",
            v,
            mix,
            "N J R",
            N,
            J,
            R,
            "S",
            S,
            "loss",
            losses,
            "margins",
            [(S - loss) // (order * N) for loss in [0] + losses],
            flush=True,
        )
        assert S > max([0] + losses)
    q.checks(A, [uniform[j] for j in (1, 3, 4, 5)])
    for j, row in enumerate(rows):
        if j not in (5, 6):
            q.check_row(j, *row, A=A)
    joint = {**q.joint, 5: (K, 1), 6: (K, 1)}
    total = q.coverage(A, uniform, rows, joint, degree8=220, cleared={5: fee, 6: fee})
    assert total == 153514922546961905654226180743766597355
    print(A, n - A, n - A + 1)


if __name__ == "__main__":
    rest()
    critical()
