"""Exact regression of the one-set cubic bit and rectangle bounds.

No packages, random search, floating point comparisons or external data.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


def falling(n):
    return n * (n - 1) * (n - 2)


def scores(p):
    chi = [0] + [1 if pow(t, (p - 1) // 2, p) == 1 else -1 for t in range(1, p)]
    S = [[chi[i - j] for j in range(p)] for i in range(p)]
    graph = p % 4 == 1
    Z = [[[0] * p for _ in range(p)] for _ in range(p)]
    for a, b, c in combinations(range(p), 3):
        res = (p - 3 + sum(S[x][a] * S[x][b] * S[x][c] for x in range(p))) % 8
        assert res in (0, 4)
        z = (2 * (res == 4) - 1) if graph else (1 - 4 * (res == 0))
        for i, j, k in permutations((a, b, c)):
            x, y, w = S[i][j], S[j][k], S[k][i]
            expected = (1 if x + y + w > 0 else -1) if graph else -x * y - y * w - w * x
            assert z == expected
            Z[i][j][k] = z
    if graph:
        assert all(
            2 * sum(Z[i][j]) == (p - 3) * S[i][j] for i in range(p) for j in range(p)
        )
    return S, Z


def extensions(p, L, bits, Q, D, delta, rho):
    """Count extensions without replacement, then thin inside each W."""
    groups = [[] for _ in range(p + 1)]
    for u in range(1 << p):
        groups[len(bits[u])].append(u)
    ext = [0] * (1 << p)
    for u in groups[L]:
        ext[u] = D[u]
    for n in reversed(range(L)):
        for u in groups[n]:
            total = sum(ext[u | (1 << i)] for i in range(p) if not (u >> i & 1))
            assert total % (L - n) == 0
            ext[u] = total // (L - n)
    b = F(3 * (p - 3), 2 * (p - L - 2))
    alpha = [F(falling(p - L), falling(p - i)) for i in range(L + 1)]
    for n in range(L + 1):
        for u in groups[n]:
            assert F(ext[u], comb(p - n, L - n)) == alpha[n] * (
                D[u] + b * (L - n) * Q[u]
            )
    if L >= 7:
        C = max(F(abs(Q[u]), len(B) ** 2 + L**2) for u, B in enumerate(bits))
        assert rho <= 5 * C
        assert C <= falling(L) * delta / (alpha[2] * (L**3 - 6 * L**2 - L))

        # The sharper envelope uses a linear term below L, quadratic above.
        def weight(n):
            return max(n * L, n * n) + F(2 * L * L, 3)

        bound = max(F(abs(Q[u])) / weight(len(B)) for u, B in enumerate(bits))
        assert rho <= F(13, 3) * bound
        assert bound * alpha[0] * (1 - F(20, 3 * L)) <= delta
        for n in range(1, p + 1):
            correction = b * max(L - n, 0)
            gain = (2 * (n - 2) + correction) * weight(n) - n * (weight(n) + weight(0))
            assert gain >= max(n, L) ** 3 * (1 - F(20, 3 * L))
    # Sum the extension totals over all s-subsets directly.
    # Check the affine A_s formula for every n and representatives W.
    for n in range(3, p + 1):
        for u in groups[n][:8]:
            a = {}
            for s in range(2, min(n, L) + 1):
                total = sum(
                    ext[sum(1 << i for i in tup)] for tup in combinations(bits[u], s)
                )
                mean = F(total, comb(n, s) * comb(p - s, L - s))
                a[s] = mean / (alpha[s] * s * (s - 1))
                assert a[s] == F((s - 2) * D[u], falling(n)) + b * (L - s) * Q[u] / (
                    n * (n - 1)
                )
            for r, t in combinations(a, 2):
                assert (t - 2) * a[r] - (r - 2) * a[t] == b * (t - r) * (L - 2) * Q[
                    u
                ] / (n * (n - 1))


def regression(p):
    graph = p % 4 == 1
    S, Z = scores(p)
    masks = range(1 << p)
    bits = [[i for i in range(p) if u >> i & 1] for u in masks]
    rows = [[sum(row[j] for j in bits[u]) for row in S] for u in masks]
    Q = [sum(rows[u][i] for i in bits[u]) for u in masks]
    D = [6 * sum(Z[i][j][k] for i, j, k in combinations(bits[u], 3)) for u in masks]
    pos = [sum(1 << j for j in range(p) if row[j] == 1) for row in S]
    neg = [sum(1 << j for j in range(p) if row[j] == -1) for row in S]
    best = [0] * (p + 1)
    max_d = [0] * (p + 1)
    overlap_checks = 0
    if graph:
        a = next(i for i in range(1, p) if S[i][0] == -1)
        for u in masks:
            v = sum(1 << (a * i % p) for i in bits[u])
            assert D[v] == -D[u]
    for u in masks:
        n = len(bits[u])
        if graph:
            assert D[u] == 2 * (n - 2) * Q[u] - sum(
                Q[u & pos[i]] + Q[u & neg[i]] for i in bits[u]
            )
        else:
            assert not Q[u]
            assert D[u] == 3 * sum(rows[u][i] ** 2 for i in bits[u]) - 3 * n * (n - 1)
        max_d[n] = max(max_d[n], abs(D[u]) if graph else D[u])
        # For each first side, the extremal n-column sum uses the n
        # greatest or n least row responses, up to the transpose sign.
        r = sorted(rows[u])
        if n:
            best[n] = max(best[n], abs(sum(r[:n])), abs(sum(r[-n:])))
        partners = (
            masks
            if p <= 7
            else (
                0,
                u,
                ~u & ((1 << p) - 1),
                ((u << 1) | (u >> (p - 1))) & ((1 << p) - 1),
                0x5555 & ((1 << p) - 1),
                (173 * u + 29) & ((1 << p) - 1),
            )
        )
        for v in partners:
            cut = sum(rows[v][i] for i in bits[u])
            x, y = u & ~v, v & ~u
            if graph:
                assert 2 * cut == Q[u | v] + Q[u & v] - Q[x] - Q[y]
            else:
                assert cut == sum(rows[u | v][i] for i in bits[u]) + sum(
                    rows[u][i] for i in bits[x]
                )
            overlap_checks += 1
    rho = [F(0)] + [F(best[m], m * m) for m in range(1, p + 1)]
    delta = [F(0)] * 4 + [F(max_d[m], falling(m)) for m in range(4, p + 1)]
    assert all(rho[i] >= rho[i + 1] for i in range(1, p))
    assert all(delta[i] >= delta[i + 1] for i in range(4, p))
    transfers = 0
    for L in range(4, p + 1):
        a = delta[L]
        for m in range(L, p + 1):
            if graph:
                assert rho[m] <= (3 + F(4, m)) * a + F(2 * (L - 1), m)
            else:
                assert rho[m] ** 2 <= F(25, 4) * (a / 3 + F(1, m))
            transfers += 1
        for k in range(1, L + 1):
            if graph:
                assert a <= (F(2 * L, L - 1) + F(L - 1, L - 2)) * rho[k] + F(
                    k - 1, L - 2
                )
            else:
                assert a <= F(3 * L * L, (L - 1) * (L - 2)) * (
                    rho[k] ** 2 + F(2 * (k - 1), L)
                )
            transfers += 1
        if graph and L + 3 <= p and (4 * L <= p or (p, L) in {(13, 7), (17, 8)}):
            extensions(p, L, bits, Q, D, a, rho[L])
        if graph and 4 * L <= p:
            assert rho[L] <= 60 * a
            transfers += 1
    print(
        f"p={p}: {len(masks)} subsets, {overlap_checks} ordered overlap checks, "
        f"{transfers} transfer bounds"
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for prime in (3, 5, 7, 11, 13, 17):
        regression(prime)
