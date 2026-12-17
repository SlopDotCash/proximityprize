#!/usr/bin/env python3
"""Exact local detecting ranks and projective pair weights for #4780.

Reuse the grid, interpolation, elimination and prescribed cubic input.
No field-size enumeration on the cubic control.
"""

import argparse
from itertools import combinations
from math import comb, prod
from random import Random

from probe_fixed_word import grid, interpolate, pivots
from probe_locator_annihilator import cubic


def detecting_rank(x, H, k, A, p, detected):
    """Rank of products of d evaluations on V_H, in complementary coordinates.

    Divide out the fixed outside-H vanisher (rescaling each row by a unit).
    Write e=h-A, d=k+1 and choose e+d sites B. Columns are the degree-e
    locators with simple zeros at B minus R, over d-subsets R of B. The
    products indexed by d-subsets of B give a nonsingular diagonal block
    on these columns. Thus the columns test all formal degree-d forms, even
    over a small field. Pivot the available diagonal rows before elimination.
    """
    d = k + 1
    B = frozenset(sorted(H)[:len(H)-A+d])
    block = {T for T in detected if B.issuperset(T)}
    zeros = [B.difference(R) for R in combinations(sorted(B), d) if R not in block]
    assert len(zeros) + len(block) == comb(len(H)-A+d, d)
    columns = [{i: prod(x[i]-x[j] for j in Z) % p for i in H-Z} for Z in zeros]

    def rows():
        for T in detected:
            if T not in block:
                yield {
                    j: prod(L[i] for i in T) % p
                    for j, L in enumerate(columns) if all(i in L for i in T)
                }

    return len(block) + len(pivots(rows(), p))


def check(x, u, v, k, A, p):
    """Enumerate witnesses by detecting circuits, retaining all messages per direction."""
    n, d = len(x), k+1
    assert n == len(u) == len(v) and len(set(x)) == n and 0 < k < A <= n
    sites = frozenset(range(n))
    # Keep the full-grid polynomial values as distinct message identifiers.
    anchors = {
        T: tuple(tuple(interpolate(x, w, T, p)) for w in (u, v))
        for T in combinations(range(n), k)
    }

    def support(w, f):
        return frozenset(i for i in sites if w[i] == f[i])

    joint, infinity = {}, {}
    for a, b in set(anchors.values()):
        H = support(v, b)
        if len(H) >= A:
            infinity[b] = H
            J = H & support(u, a)
            if len(J) >= A:
                joint[a, b] = J
    assert all(len(J & L) < k for J, L in combinations(joint.values(), 2))

    bad = {}
    for T in combinations(range(n), d):
        i = T[-1]
        a, b = anchors[T[:-1]]
        if v[i] != b[i]:
            z = (a[i]-u[i])*pow(v[i]-b[i], -1, p) % p
            f = tuple((c+z*t) % p for c, t in zip(a, b))
            H = frozenset(j for j in sites if (u[j]+z*v[j]-f[j]) % p == 0)
            if len(H) >= A:
                bad[z, f] = H
    if p <= 13:
        # Independent exhaustive direction scan, including several fits at the same z.
        brute = {}
        for z in range(p):
            w = [(c+z*t) % p for c, t in zip(u, v)]
            for S in anchors:
                f = tuple(interpolate(x, w, S, p))
                H = support(w, f)
                if len(H) >= A and not H <= support(v, anchors[S][1]):
                    brute[z, f] = H
        assert brute == bad

    def dim(H):
        return comb(len(H)-A+d, d)

    def local(H, side, fits):
        w = (u, v)[side]
        detected = [T for T in combinations(sorted(H), d)
                    if w[T[-1]] != anchors[T[:-1]][side][T[-1]]]
        large = [H & J for J in fits if len(H & J) >= A]
        assert all(len(K & L) < k for K, L in combinations(large, 2))
        observed = detecting_rank(x, H, k, A, p, detected)
        price = dim(H) - sum(map(dim, large))
        assert price == observed, (x, H, k, A, p, observed, price)
        return price

    costs = {}
    for key, H in bad.items():
        costs[key] = local(H, 1, infinity.values())
        assert costs[key] == dim(H) - sum(dim(J) for J in joint.values() if J <= H)
        assert costs[key] > 0
    full_rank = local(sites, 1, infinity.values())
    finite = sum(costs.values())
    assert finite <= full_rank
    # At infinity v is the received word and u is the detecting direction.
    extra = 0
    for b, H in infinity.items():
        heads = [J for (_, t), J in joint.items() if b == t]
        extra += local(H, 0, heads)
    persistent = sum(map(dim, joint.values()))
    projective = finite + extra + persistent
    assert projective == finite + sum(map(dim, infinity.values())) <= dim(sites)
    if A == d:
        assert projective == dim(sites)  # Each d-set is charged once.
    for H, K in combinations([*bad.values(), *infinity.values()], 2):
        if len(H & K) >= A:
            assert H & K in joint.values()
    return costs, joint, (finite, extra, persistent, dim(sites))


def affine_control():
    """A proper three-flat of scalar/cubic pairs in dimension five."""
    p, A, d = 97, 6, 3
    x = list(range(14))
    P, Q = [[t**j % p for t in x] for j in (3, 2)]
    # E = {(z, P + z Q + a + b X)}. A direction (1,g) belongs to dir E
    # exactly when g - Q is affine linear. The residual code has dimension two.
    u = [(t+b) % p for t, b in zip(P, [0]*10 + [96, 96, 3, 4])]
    v = [(t+b) % p for t, b in zip(Q, [0]*6 + [1]*6 + [0, 0])]
    costs, _, totals = check(x, [(a-b) % p for a, b in zip(u, P)],
                             [(a-b) % p for a, b in zip(v, Q)], d-1, A, p)
    assert totals == (43, 10, 1, 165)
    rows = []
    for (z, f), weight in costs.items():
        H = [i for i in x if (u[i]+z*v[i]-P[i]-z*Q[i]-f[i]) % p == 0]
        assert (z, len(H), weight) in ((0, 10, 34), (1, 8, 9))
        # All complementary locators for this full hit set, in evaluation coordinates.
        for j in range(len(H)-A+1):
            rows.append({i: x[i]**j*prod(x[i]-x[t] for t in x if t not in H)
                         for i in H})
    m = len(pivots(rows, p))
    assert m == 7 and totals[0] <= comb(m-1+d, d) == 84 < totals[3]
    print("proper flat, finite / joint span capacity / full capacity", totals[0], 84, totals[3])


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    rng = Random(4780)
    trials = pairs = collisions = 0
    for p in (7, 11, 13):
        for k in (1, 2, 3):
            for i in range(16):
                n = rng.randint(k+3, min(9, p))
                A = rng.randint(k+1, n-1)
                x = rng.sample(range(p), n)
                u, v = ([rng.randrange(p) for _ in x] for _ in range(2))
                if i % 4 == 0:
                    u[:n-1] = [0]*(n-1)
                costs, _, _ = check(x, u, v, k, A, p)
                trials += 1
                pairs += len(costs)
                collisions += len(costs) - len({z for z, _ in costs})
    assert collisions > 0
    print("random cases, bad pairs, excess over distinct labels", trials, pairs, collisions)

    # Two quadratic heads of size seven overlap in two sites. The z=0
    # message has 12 hits, the z=1 message nine, with a shared joint head.
    x = list(range(14))
    u = [0]*12 + [96]*2
    v = [0]*7 + [i*(i-1) % 97 for i in range(7, 12)] + [1]*2
    costs, heads, totals = check(x, u, v, 3, 5, 97)
    zero = (0,)*14
    assert costs[0, zero] == 330 - 2*15 and costs[1, zero] == 70 - 15
    assert sorted(map(len, heads.values())) == [7, 7] and totals == (395, 0, 30, 715)
    print("two intersecting heads, local weights", costs[0, zero], costs[1, zero], totals)

    affine_control()
    p = 65537
    x = grid(16, p)
    u, v = cubic(x, p)
    costs, heads, totals = check(x, u, v, 4, 8, p)
    assert len(costs) == len({z for z, _ in costs}) == 29 and not heads
    assert totals == (29, 0, 0, 1287)
    print("cubic, finite / infinity / persistent / capacity", totals)
    step = [0]*8 + [1]*8
    for u, v, expected in (([0]*16, step, (1285, 0, 2, 1287)),
                           (step, [0]*16, (0, 1285, 2, 1287))):
        _, heads, totals = check(x, u, v, 4, 8, p)
        assert len(heads) == 2 and totals == expected
        print("persistent", totals)


if __name__ == "__main__":
    main()
