"""Replay the anchor identities, cut extraction and sign-test bound on finite arrays."""

import argparse
from cmath import exp, pi
from fractions import Fraction as F
from itertools import permutations, product
from random import Random


def arithmetic():
    delta = F(6, 10**6)
    assert 40 * delta < F(1, 8) ** 4
    lower = (F(1, 4) - delta) ** 4
    rho = F(1, 8)
    upper = F(1, 512) + delta / 32 + (rho + 5 * rho**2) / 128 + 54 * delta
    assert lower > F(390, 100000) > F(388, 100000) > upper
    return float(lower), float(upper)


def field(p, n, rng):
    labels = rng.sample(range(p), 2 * n)
    A, C = labels[:n], labels[n:]
    inv = lambda x: pow(x, -1, p)
    X = lambda a, r, b, s: (a - b) * (r - s) * inv((a - s) * (r - b)) % p
    Z = lambda a, r, b, s: (a - r) * (b - s) * inv((a - b) * (r - s)) % p
    count = 0
    for (a, r, c, t), (b, s, d, v) in product(permutations(A, 4), permutations(C, 4)):
        assert Z(a, r, b, s) == (1 - inv(X(a, r, b, s))) % p
        z = Z(a, r, b, s) * Z(c, t, d, v) * inv(Z(a, r, d, v) * Z(c, t, b, s)) % p
        assert z * X(a, c, b, d) * X(r, t, s, v) % p == 1
        count += 1
    return count


def graph(n, rng, mode):
    sites = range(n)
    pairs = list(product(sites, repeat=2))
    N = len(pairs)
    g = {q: rng.choice((-1, 1)) for q in pairs}

    def hprod(h, q, v):
        a, r = q
        b, s = v
        return h[a, b] * h[a, s] * h[r, b] * h[r, s]

    edges = set()
    for a, r in pairs:
        for b, s in pairs:
            if a < r and b < s:
                active = hprod(g, (a, r), (b, s)) < 0 if mode else rng.randrange(2)
                if active:
                    if rng.randrange(2):
                        b, s = s, b
                    edges.update([((a, r), (b, s)), ((r, a), (s, b))])
    U = lambda q, v: int((q, v) in edges or (q, v[::-1]) in edges)
    sign = lambda q, v: 1 - 2 * U(q, v)
    triples = list(product(sites, repeat=3))
    bad = []
    for flip in (False, True):

        def f(q, v):
            return sign(v, q) if flip else sign(q, v)

        bad.append(
            sum(
                f(q, (x, y)) * f(q, (y, z)) * f(q, (z, x)) < 0
                for q in pairs
                for x, y, z in triples
            )
        )
    errs = 0
    best = N * N + 1
    for t, v in pairs:
        h = {(a, b): sign((a, t), (b, v)) for a, b in pairs}
        error = sum(hprod(h, q, w) != sign(q, w) for q in pairs for w in pairs)
        errs += error
        if error < best:
            H, best = h, error
    assert errs <= (2 * bad[0] + bad[1]) * n
    if mode:
        assert best == 0
    norm4 = sum(hprod(H, q, w) for q in pairs for w in pairs)
    assert norm4 == sum(sum(H[a, b] * H[r, b] for b in sites) ** 2 for a, r in pairs)
    # Every row of the unscaled Gram matrix is nonnegative and has sum <= norm4.
    vectors = {q: [hprod(H, q, v) for v in pairs] for q in pairs}
    for vec in vectors.values():
        gram = [
            sum(x * y for x, y in zip(vec, other, strict=True))
            for other in vectors.values()
        ]
        assert min(gram) >= 0 and sum(gram) <= norm4

    def moments(link):
        out = [sum((i, j) in link for j in sites) for i in sites]
        inc = [sum((j, i) in link for j in sites) for i in sites]
        adj = link | {(j, i) for i, j in link}
        tri = sum(
            (i, j) in adj and (i, k) in adj and (j, k) in adj for i, j, k in triples
        )
        total = sum(x * x for x in out + inc)
        assert 2 * total <= n * len(adj) + tri
        return total

    row = {q: moments({v for u, v in edges if u == q}) for q in pairs}
    col = {w: moments({u for u, v in edges if v == w}) for w in pairs}
    cycles = forbidden = missed = 0
    for q, w in edges:
        ns = [
            (u, v) for u in pairs if (u, w) in edges for v in pairs if (q, v) in edges
        ]
        tests = 0
        for u, v in ns:
            j0 = (u[0], q[0]), (v[0], w[0])
            j1 = (u[1], q[1]), (v[1], w[1])
            good = hprod(H, *j0) == hprod(H, *j1) == 1 and hprod(H, u, v) == -1
            tests += good
            if (u, v) in edges:
                cycles += 1
                forbidden += int(U(*j0) or U(*j1))
                missed += int(not good and not U(*j0) and not U(*j1))
        # Evaluate the two different operator exponents on this corner.
        rho = (norm4 / N**2) ** 0.25
        assert (
            8 * tests - len(ns)
            <= 5 * rho**2 * N * len(ns) ** 0.5
            + rho * n * (row[q] * col[w]) ** 0.5
            + 1e-10
        )
    assert missed <= 3 * best * N * N
    assert len(edges) ** 4 <= N**4 * cycles
    return cycles, forbidden


def box(p, rng):
    n = 4
    labels = rng.sample(range(p), 2 * n)
    A, C = labels[:n], labels[n:]
    g = next(
        x for x in range(2, p) if len({pow(x, j, p) for j in range(p - 1)}) == p - 1
    )
    logs = {pow(g, j, p): j for j in range(p - 1)}
    freq = rng.sample(range(p - 1), int(p**0.5))
    coeff = {i: exp(2j * pi * rng.random()) / p**0.5 for i in freq}

    def character(i, z):
        return exp(2j * pi * (i * logs[z] % (p - 1)) / (p - 1))

    rows, cols = list(permutations(A, 2)), list(permutations(C, 2))
    Z, W = {}, {}
    mass = 0
    for (a, r), (b, s) in product(rows, cols):
        e = ((a, r), (b, s))
        z = Z[e] = (a - r) * (b - s) * pow((a - b) * (r - s), -1, p) % p
        value = sum(coeff[i] * character(i, z) for i in freq)
        W[e] = value.conjugate() / abs(value) if abs(value) >= 0.2 else 0
        mass += abs(W[e] * value)
    total = len(Z)
    power = 0
    for i in freq:
        F = {e: W[e] * character(i, z) for e, z in Z.items()}
        tr = sum(
            abs(sum(F[q, v] * F[r, v].conjugate() for v in cols)) ** 2
            for q, r in product(rows, repeat=2)
        )
        assert abs(sum(F.values()) / total) ** 4 <= tr / total**2 + 1e-10
        power += abs(coeff[i]) * tr
    assert (mass / total) ** 4 <= power / total**2 + 1e-10
    direct = 0
    for q, r, u, v in product(rows, rows, cols, cols):
        z = Z[q, u] * Z[r, v] * pow(Z[q, v] * Z[r, u], -1, p) % p
        w = W[q, u] * W[r, v] * (W[q, v] * W[r, u]).conjugate()
        direct += w * sum(abs(coeff[i]) * character(i, z) for i in freq)
    assert abs(power - direct) / total**2 < 1e-10
    return total**2


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to run this probe.")
    rng = Random(762)
    print("strict lower and upper bounds", *arithmetic())
    print("complex box terms", sum(box(p, Random(p)) for p in (11, 17, 37)))
    print("field checks", sum(field(p, n, rng) for p, n in [(11, 4), (17, 5), (37, 6)]))
    graphs = [
        graph(n, rng, mode)
        for mode in (False, True)
        for n in (3, 4, 5, 6)
        for _ in range(10)
    ]
    print(
        "graphs, four-edge events, activated corners",
        len(graphs),
        *map(sum, zip(*graphs)),
    )
