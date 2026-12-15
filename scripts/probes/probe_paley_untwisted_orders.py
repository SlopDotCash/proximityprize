"""Check both signed Gram order identities by direct determinants."""

import argparse

"""Direct univariate determinants for the two untwisted axis orders."""
from itertools import product
from math import comb


def times(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % p
    return c


def det(M, p):
    n = len(M)
    D = {0: [1]}
    for row in M:
        U = {}
        for m, v in D.items():
            for j, e in enumerate(row):
                if m >> j & 1 or not any(e):
                    continue
                t = m | 1 << j
                z = U.setdefault(t, [0])
                w = times(v, e, p)
                if len(w) > len(z):
                    z.extend([0] * (len(w) - len(z)))
                for k, x in enumerate(w):
                    z[k] = (z[k] + (-1) ** ((m >> j).bit_count()) * x) % p
        D = U
    return D[(1 << n) - 1]


def C(x, p):
    return (pow(x, (p - 1) // 2, p) + 1) % p - 1


def vals(p, A, s, X, eps, wt):
    d = (p - 1) // 2
    h = len(A) // 2
    M = []

    def e(u, i, r, v):
        if v:
            return [
                pow(u, i, p) * comb(r, l) * pow(-u, r - l, p) % p for l in range(r + 1)
            ]
        return [pow(u, i, p) * pow(s - u, r, p) % p]

    for u, w in zip(A, wt):
        M.append(
            [e(u, i, d - 1, X) for i in range(h + 1)]
            + [[w * t % p for t in e(u, i, d, not X)] for i in range(h)]
        )
    M.append([[0]] * h + [[(-1) ** (d - 1)]] + [[0]] * (h - 1) + [[eps * (-1) ** d]])
    f = det(M, p)
    return [
        next(
            (
                l
                for l in range(len(f))
                if sum(
                    c * comb(i, l) * pow(t, i - l, p)
                    for i, c in enumerate(f)
                    if c and i >= l
                )
                % p
            ),
            999,
        )
        for t in range(p)
    ]


def check(p, A):
    n = 0
    for wt in product([-1, 1], repeat=len(A)):
        for s in range(p):
            if s in A:
                continue
            for eps in [1, -1]:
                xo = vals(p, A, s, True, eps, wt)
                yo = vals(p, A, s, False, eps, wt)
                for t in range(p):
                    if t in A or t == s:
                        continue
                    g = sum(w * C(t - u, p) * C(s - u, p) for u, w in zip(A, wt))
                    r = (abs(g + eps) - 1) // 2
                    assert (xo[t], yo[t]) == (r * (r + 1), r * r), (
                        p,
                        A,
                        wt,
                        s,
                        t,
                        eps,
                        g,
                        xo[t],
                        yo[t],
                    )
                    n += 1
    print(p, A, n, "axis pairs verified")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O to enable all arithmetic checks")
    check(5, [0, 2])
    check(7, [0, 1, 3, 5])
    check(11, [1, 2, 3, 7])
    check(13, [0, 2, 4, 5, 8, 10])
