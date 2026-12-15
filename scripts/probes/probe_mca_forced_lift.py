"""Reproduce the sharp global-forcing count and direct finite examples."""

import argparse
from math import comb, prod
from random import Random


def schedule(g, k, d, u):
    h = (2 * k - 1) // g + 1
    assert h >= 6 and (h > 6 or not u)
    R = h * g - 2 * k
    U = k - 2 * d - 1 - 2 * u
    a = g - u - d
    degrees = [a, a, a - 2, a] + [g] * (h - 4)
    zero = [0, 1]
    groups = [zero, [2, 3]]
    if h == 6:
        triple = zero
        zero.append(4)
    else:
        triple = [4, 5, 6]
        groups.append(triple)
    groups.extend([i] for i in range(sum(map(len, groups)), h))
    assert sum(degrees) == 2 * U + R
    for i in triple:
        degrees[i] -= R
    assert 0 <= R < min(U, g) and min(degrees) > 0
    M = U - R
    assert sum(degrees) == 2 * M
    assert all(sum(degrees[i] for i in group) <= M for group in groups)
    return groups, triple, degrees, R


def production():
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    n = 2**30
    k = n // 2
    assert (p - 1) % n == 0 and pow(7, (p - 1) // 2, p) == p - 1
    assert comb(4 * 61679, 17) > p and 34 * (256 * 61679 - 1) == 536853982 < k
    assert 64 + n * (1 + 64 + 64**2) < p
    lo, hi = k - 520091245, k - 342360225
    count = 0
    for h in range(6, 65):
        a, b = max(lo, (n - 1) // h + 1), min(hi, (n - 1) // (h - 1))
        assert a <= b
        for g in (a, b):
            assert (n - 1) // g + 1 == h
            for d in range(2, 18):
                schedule(g, k, d, 0 if h == 6 else 100)
                count += 1
    assert count == 1888
    print("Affine interval endpoints", count, "from", lo, "through", hi)


def grid(z, p):
    out = [pow(z, i, p) for i in range(128)]
    assert len(set(out)) == 128 and pow(z, 64, p) == p - 1
    return out


def parity(hits, grid_values, k, p):
    """Barycentric parity equations on a mark, no patch logic."""
    xs = {i: grid_values[i] for i in hits}
    row = {
        i: pow(prod(x - y for j, y in xs.items() if i != j), -1, p)
        for i, x in xs.items()
    }
    for _ in range(len(hits) - k):
        yield row
        row = {i: w * xs[i] % p for i, w in row.items()}


def rank(marks, labels, G, p):
    # Quotient each row by RS by making the first k entries zero.
    pivots = {}
    for hits, (a, b) in zip(marks, labels):
        for eq in parity(hits, G, 64, p):
            row = [(coef * eq.get(i, 0)) % p for coef in (a, b) for i in range(64, 128)]
            for j in range(128):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    u = pow(row[j], -1, p)
                    pivots[j] = [(v * u) % p for v in row[j:]]
                    break
                row[j:] = [(v - row[j] * u) % p for v, u in zip(row[j:], pivots[j])]
    return len(pivots)


def example(g):
    k, p = 64, 12289
    G = grid(12149, p)
    P, Q = {1, 11}, {4, 21}
    d = 2
    h = 127 // g + 1
    u = 0 if h == 6 else 3
    groups, triple, degrees, R = schedule(g, k, d, u)

    def L(S, i):
        return prod(G[i] - G[j] for j in S) % p

    def div(b, c):
        return b * pow(c, -1, p) % p

    def ratio(i):
        return div(-L(P, i), L(Q, i))

    def dot(l, v):
        return (l[0] * v[0] + l[1] * v[1]) % p

    assert ratio(0) == ratio(64) and sum(P | Q) < 64
    order = [j for group in groups for j in group for _ in range(degrees[j])]
    M = len(order) // 2
    events = [triple] * R + list(zip(order[:M], order[M:], strict=True))
    I = set(range(128))
    rng = Random(2727 + g)
    for _ in range(200):
        pick = rng.sample(sorted(I - P - Q - {0, 64}), u + d - 1)
        A0 = set(pick) | {0, 64}
        y, *rest = rng.sample(sorted(I - A0 - P - Q), u + 1)
        C0 = P | Q | {y} | set(rest)
        O = set(rng.sample(sorted(I - A0 - C0), k - d - 1))
        A, C = A0 | O, C0 | O
        out = sorted(I - A - C)
        assert len(events) == len(out)
        F = [(L(O, i) * L(P, i) % p, L(O, i) * L(Q, i) % p) for i in range(128)]
        labels = [(1, 0), (0, 1), (1, ratio(0))] + [
            (1, rng.randrange(p)) for _ in range(h - 3)
        ]
        if len(set(labels)) != h:
            continue
        anchors = [A | P, A | Q, C | {0, 64}, C] + [set() for _ in range(h - 4)]
        centres = [[(0, 0)] * 128] * 2 + [F, F] + [[] for _ in range(h - 4)]
        if h == 6:
            centres[4] = centres[0]
            anchors[4] = A
        for j, group in enumerate(groups[2:]):
            S = {pick[0], 0 if h == 6 else pick[j + 1]}
            for l in group:
                centres[l] = [
                    tuple(L(O, i) * div(L(S, i), L(S, y)) * L(T, y) % p for T in (P, Q))
                    for i in range(128)
                ]
                anchors[l] = O | S | {y}
        rhs = [
            [dot(label, v) for v in centre]
            for label, centre in zip(labels, centres, strict=True)
        ]
        rec = {i: (0, 0) for i in A}
        rec.update({i: F[i] for i in C})
        marks = [set(S) for S in anchors]
        for i, event in zip(out, events, strict=True):
            j, l = event[:2]
            a, b = labels[j]
            c, f = labels[l]
            det = a * f - b * c
            rec[i] = (
                div(f * rhs[j][i] - b * rhs[l][i], det),
                div(a * rhs[l][i] - c * rhs[j][i], det),
            )
            for r in event:
                marks[r].add(i)
        if all(
            S == {i for i in I if dot(l, rec[i]) == v[i]}
            for l, v, S in zip(labels, rhs, marks, strict=True)
        ):
            break
    else:
        raise AssertionError("No exact realization")
    assert len({frozenset(S) for S in marks}) == h
    for S, l in zip(marks, labels, strict=True):
        assert len(S) == k + g
        residual = [
            tuple(sum(w * rec[i][j] for i, w in row.items()) % p for j in (0, 1))
            for row in parity(S, G, k, p)
        ]
        assert all(dot(l, v) == 0 for v in residual)
        assert any(v != (0, 0) for v in residual)
    source = rank(marks, labels, G, p)
    assert source < 128
    q = 65537
    target = grid(pow(3, 512, q), q)

    def locator(S, i):
        return prod(target[i] - target[j] for j in S) % q

    assert (locator(P, 0) * locator(Q, 64) - locator(Q, 0) * locator(P, 64)) % q
    dest = rank(marks, [(1, i + 7) for i in range(h)], target, q)
    assert dest == 128
    print("g, marks, excess, quotient ranks", g, h, R, source, dest)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    production()
    for g in range(16, 25):
        example(g)
