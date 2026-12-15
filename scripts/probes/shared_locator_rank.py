"""Joint message and locator dimensions. See shared-locator-rank.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201


def rank(rows, p):
    piv = {}
    for row in rows:
        x = [v % p for v in row]
        for j, v in enumerate(x):
            if x[j]:
                if j not in piv:
                    u = pow(x[j], -1, p)
                    piv[j] = [z * u % p for z in x]
                    break
                q = x[j]
                x = [(z - q * w) % p for z, w in zip(x, piv[j], strict=True)]
    return len(piv)


def loc(T, x, p):
    return prod(x - a for a in T) % p


def shifts(rows, p, X, u):
    return [
        [
            [a * pow(x, j, p) % p for a, x in zip(row, X, strict=True)]
            for j in range(u + 1)
        ]
        for row in rows
    ]


def restriction(V, U, p):
    vv, uu = [[row for block in blocks for row in block] for blocks in (V, U)]
    R, S = rank(uu, p), rank(vv, p)
    m = len(V)
    a, b = len(U[0]), len(V[0])
    assert all(rank(t, p) == a for t in U) and all(rank(t, p) == b for t in V)
    r = R - a
    assert m * comb(r + b - 1, r) <= comb(S + r - 1, r)
    # Restrict homogeneous polynomials on ambient V to each V_i. Pivot
    # coordinates span the dual, so form monomials only in those.
    J = []
    for j in range(len(vv[0])):
        if rank(([row[k] for k in J + [j]] for row in vv), p) > len(J):
            J.append(j)
        if len(J) == S:
            break
    cols = list(combinations_with_replacement(J, r))

    def column(c):
        out = []
        for v in V:
            terms = {(): 1}
            for j in c:
                tmp = {}
                for ex, cf in terms.items():
                    for b0, base in enumerate(v):
                        idx = tuple(sorted(ex + (b0,)))
                        tmp[idx] = (tmp.get(idx, 0) + cf * base[j]) % p
                terms = tmp
            out.extend(
                terms.get(exp, 0) for exp in combinations_with_replacement(range(b), r)
            )
        return out

    k = m * comb(r + b - 1, r)
    assert rank((column(c) for c in cols), p) == k
    return (R, S, a, b, r, k, len(cols))


def example(p):
    # length 16 quotient 8. messages H(X) (Y^3-L_T(Y)), Y=X^2
    x = next(
        pow(a, (p - 1) // 16, p)
        for a in range(2, 200)
        if pow(a, (p - 1) // 2, p) == p - 1
    )
    X = [pow(x, j, p) for j in range(16)]
    A = sorted({z * z % p for z in X} - {1})
    assert len(set(X)) == 16 and len(A) == 7
    y = [(z - 1) * pow(z, 6, p) % p for z in X]
    err = []
    ll = []
    for T in combinations(A, 3):
        u = [(z - 1) * loc(T, z * z, p) % p for z in X]
        f = [(w - a) % p for w, a in zip(y, u, strict=True)]
        # Degree <6 by Lagrange interpolation using weights z on mu_16
        assert all(
            sum(a * pow(z, j + 1, p) for a, z in zip(f, X, strict=True)) % p == 0
            for j in range(10)
        )
        E = [z for z, a in zip(X, u) if a]
        assert len(E) == 9
        v = [loc(E, z, p) for z in X]
        err.append(u)
        ll.append(v)
    assert len(set(map(tuple, err))) == 35 == comb(3 + 4, 3)
    assert (rank(err, p), rank(ll, p)) == (4, 5)
    for i, j in product(range(35), repeat=2):
        assert sum(bool(a * b) for a, b in zip(err[i], ll[j], strict=True)) >= 2 * (
            i != j
        )
        if i == j:
            assert not any(a * b for a, b in zip(err[i], ll[j], strict=True))
    U = shifts(err, p, X, 0)
    V = shifts(ll, p, X, 0)
    assert restriction(V, U, p) == (4, 5, 1, 1, 3, 35, 35)
    assert restriction(U, V, p) == (5, 4, 1, 1, 4, 35, 35)
    # only one side thickened at once, since A-k=1
    if p == 17:
        assert restriction(shifts(ll, p, X, 1), U, p) == (4, 10, 1, 2, 3, 140, 220)
        assert restriction(shifts(err, p, X, 1), V, p) == (5, 8, 1, 2, 4, 175, 330)
    return len(err)


def one_block(r, s, j, d):
    assert r > j and s >= d >= 1
    return comb(r + s, r) - comb(r + s - d + 1, r) + comb(j + s - d + 1, j)


def jet_bound(r, s, j, d, b):
    """Coefficient bound with b blocks of nearly equal lengths."""
    a, re = divmod(r, b)
    assert a > j
    P = [1] + [0] * s
    for t in range(b):
        h = a + (t < re) - j
        Q = P[:]
        for i in range(1, h + 1):
            f = (-1) ** i * comb(h, i)
            for x in range(s - d - i + 2):
                Q[x + d - 1 + i] += P[x] * f
        P = Q
    return sum(v * comb(s - x + r, r) for x, v in enumerate(P))


def enumerate_monomials(r, s, j, d, b):
    """Small direct count, using a fixed common monomial in each block."""
    a, re = divmod(r, b)
    lead = []
    n = 0
    for t in range(b):
        k = a + (t < re)
        for i in range(n + j, n + k):
            lead.append((n,) * (d - 1) + (i,))
        n += k
    return sum(
        not any(all(v.count(i) >= z.count(i) for i in set(z)) for z in lead)
        for v in combinations_with_replacement(range(r + 1), s)
    )


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions for rank checks")
    B = BLS >> 128
    assert (P1 >> 128, P2 >> 128, B) == (
        2**30,
        2**31,
        154095187621958656428822154526901524485,
    )
    for cap, d, lo, hi in (
        (2**30, 33, 16, 17),
        (2**31, 34, 16, 18),
        (B, 131, 62, 69),
        (2**128 - 1, 132, 64, 68),
    ):
        assert comb(d - 1, (d - 1) // 2) <= cap
        assert [r for r in range(d + 1) if comb(d, r) > cap] == list(range(lo, hi + 1))
        print("budget, minimum sum, range", cap, d, lo, hi)
    for r in range(4, 10):
        for s in range(1, 6):
            for d in (1, 2, 3, 4):
                for b in range(1, r // 2 + 1):
                    assert jet_bound(r, s, 1, d, b) == enumerate_monomials(
                        r, s, 1, d, b
                    )
    for r in range(62, 70):
        s = 131 - r
        assert jet_bound(r, s, 4, 6, 1) == one_block(r, s, 4, 6)
    values = [jet_bound(r, 131 - r, 4, 6, 10) for r in range(62, 70)]
    assert max(values) == 149587748802559631598458196802601583438 < B
    print("ten blocks, order four, degree six", values)
    for p in (17, 97, P1, P2, BLS):
        assert example(p) == 35
        print("sharp length-16 example", p)
    h = 2**30 // 256
    assert (BLS - 1) % 2**30 == 0 and comb(255, 128) > B and 129 * h - 1 == 541065215


if __name__ == "__main__":
    check()
