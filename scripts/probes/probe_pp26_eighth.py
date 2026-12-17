#!/usr/bin/env python3
"""Exact survivor-conditioned MCA certificate at rate 1/8.

Run from the checkout: python3 -B scripts/probes/probe_pp26_eighth.py
Only Python's standard library and existing repository arithmetic routines
are used. No saved search data, external service, or floating point is used.
The geometry is a written proof in pp26-eighth.md, not a Lean theorem.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil

import probe_mca_interval_minor as prior

c, ac = prior.c, prior.ac
n, k, D = prior.n, prior.k, prior.D
A = 322199888
B = c.B
ENTRIES = ((3620, 160, 64), (1170, 57, 16), (560, 32, 10))
AUX = ((5150, 290, 119), (42750, 2880, 1200), (244500, 5281, 2112))
T = 27 * D // 2


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


@cache
def reservation(s):
    """Unrounded cost of all three disjoint rounds, conditioned on survivor s."""
    vectors = []
    residuals = []
    for e, u in zip(ENTRIES, AUX, strict=True):
        g = subtract(e, s)
        assert min(g) >= 0
        # Padding is needed when the residual jet degree or height is tiny.
        w = max(g[2] + 2, 3)
        d = max(g[1], w + 1)
        h = max(g[0], d + 1, 8)
        body = h, d, w
        assert h > d > w >= 3 and k * h >= n - A + 1
        assert all(x <= y for x, y in zip(g, body, strict=True))
        v = tuple(F(4 * k**3 * c.hc.mixed5(body, e0, u), 4320) for e0 in c.hc.UNITS)
        assert min(v) > 0
        vectors.append(v)
        residuals.append(g)
    envelope = (F(0),) * 3
    bound = F(0)
    for v, g in zip(vectors, residuals, strict=True):
        next_envelope = tuple(max(x, y) for x, y in zip(envelope, v, strict=True))
        bound += dot(subtract(next_envelope, envelope), g)
        envelope = next_envelope
    return bound


@cache
def exceptional():
    return ac.exceptional(k, A, (3620, 160, 66))


@cache
def prefix(s):
    return exceptional() + ceil(reservation(s))


@cache
def direct_total(h, d, w, a):
    return prefix((h, d, w)) + c.single(k, A, h, d, w, a)


@cache
def direct_limit(d, w, a):
    lo = max(d, (w + 2) // 3)
    good = [h for h in range(lo, 561) if direct_total(h, d, w, a) <= B]
    end = max(good, default=lo - 1)
    # The direct region used below is an interval by explicit enumeration.
    assert good == list(range(lo, end + 1))
    return end


def profiles():
    rows = prior.rows.copy()
    for name in ('E1', 'E2d', 'E3', 'E3x'):
        r = rows[name]
        rows[name] = (*r[:7], T, *r[8:])
    r = rows['E4a']
    rows['E4a'] = (*r[:3], 300, *r[4:])
    r = rows['E4b']
    rows['E4b'] = (*r[:2], 300, *r[3:])
    return rows


def uniform():
    p = prior.pr
    tall = p[4][1].copy()
    tall[2] = (2, 2, 6, F(27, 2))
    tests = [
        ((67, 64, 3620, 16), []),
        ((121, 119, 4900, 29), p[1][1][:1]),
        ((121, 119, 5150, 29), p[1][1][1:]),
        p[2],
        ((2200, 2112, 244500, 528), p[3][1]),
        (p[4][0], tall),
        p[5],
    ]
    caps = [c.uniform(D, A, *p0) for p0 in tests]
    assert caps[0] == ENTRIES[0]
    assert caps[2:5] == list(AUX)
    assert all(x <= y for x, y in zip(caps[1], caps[2], strict=True))
    return tests, caps


def signed(name, row, z, *, limit=direct_limit):
    """All g, all d, and the affine h/delta endpoints outside the direct region."""
    w, a, x, y, dlo, dhi, lo, hi, m, W, L, V, H, i, b = row
    U = None
    if z is not None:
        U = W // 2
        if z == 2:
            if name in ('E1', 'E6'):
                U = W * 59 // 100
            if name == 'E2d':
                U, i = 528598, 40236
            if name == 'E3':
                U, i = 516136, 40281
            if name == 'E3x':
                U = W * 55 // 100
        assert (w, a) == (6, 1) and z in (2, 3)
    assert H - y >= max(V, m + i * b + W)
    assert max(H, (m + i * b) * A) < ac.P
    assert i > 0 and (b != 4 or i % 3 == 0)

    def rank(q, w0, l0, h0, u0):
        return c.rank(q, w0, l0, h0) if z is None else prior.rankj(q, w0, l0, h0, u0)

    def pop(w0, l0, v0, h0, u0):
        return prior.old.pop(w0, l0, v0, h0) if z is None else prior.popz(w0, l0, v0, h0, u0)

    reduced_u = None if z is None else U - z
    N, J = pop(W, L, V, H, U)
    costs = []
    for g in range((m + i - 1) // i + b + 1):
        q = m + i * (b - g)
        R = rank(q, W, L, H, U)
        R0 = rank(q - g, W - w, L - a, H, reduced_u)
        R1 = rank(q - g, W - w, L - a, H - 1, reduced_u)
        assert R0 >= R1 >= 0
        costs.append((R - R0, R0 - R1))
    assert costs[-1] == (0, 0)
    values = []
    count = 0
    critical = None
    for d in range(dlo, dhi + 1):
        left = max(x, d, limit(d, w, a) + 1)
        if left > y:
            continue
        P0, K0 = pop(W - w, L - a, V - d, H, reduced_u)
        P1, K1 = pop(W - w, L - a, V - d, H - 1, reduced_u)
        for h in sorted({left, y}):
            P, K = P0 - h * (P0 - P1), K0 - h * (K0 - K1)
            dim = N - P
            assert dim > 0 and P >= 0
            ends = {max(lo, d * D), hi}
            if b == 4 and max(lo, d * D) <= D + 3 * A <= hi:
                ends.add(D + 3 * A)
            for delta in sorted(ends):
                assert d * D <= delta <= hi
                eta = min(A - D, F(delta - 4 * D, 3)) if b == 4 else A - D
                M = (m + b * i) * A - i * (delta + eta)
                assert M > 0
                for g, (r0, r1) in enumerate(costs):
                    val = dim * M + P * delta - D * (J - K) - n * (r0 + h * r1)
                    assert val > 0, (name, z, h, d, delta, g, val)
                    count += 1
                    values.append((F(val, m * dim), h, d, delta, g))
                    if (name, z, h, d, delta, g) == ('E1', 2, limit(9, 6, 1) + 1, 9, 9 * D, 5):
                        critical = val, m * dim, val - dim * (m + 4 * i)
    fee = c.mixed(k, A, (y, max(dhi, w + 3), w), (H, V, W), a == 1)
    # All signed routes are also affordable with the unreserved prefix.
    assert prefix((0, 0, 0)) + fee <= B
    if not values and limit is not direct_limit:
        return 0, None, fee
    vmin, *where = min(values)
    print('signed', name, z, 'comparisons', count, 'floor', vmin // 1, 'at', where, 'fee', fee, flush=True)
    return count, critical, fee


def coverage(rows, tests, caps, fees, *, cost=direct_total, limit=direct_limit):
    """Every residual shape and every integer weighted degree, plus pairs/empty."""
    ordinary = prefix((0, 0, 0))
    last = [c.mixed(k, A, (560, 32, w), u) for w, u in zip((7, 5), caps[-2:], strict=True)]
    boxes = prior.old.boxes + [(282, 15)]
    last += [c.hc.direct5(k, A, *r) for r in boxes]
    assert ordinary + max(last + fees) <= B
    peak = (ordinary + max(last + fees), 'uniform/signed/box')
    counts = [0, 0, 0]
    for w in range(3, 8):
        for a in range(1, w // 3 + 1):
            for d in range((w + 2) // 3, 33):
                ints = []
                # Tall and Short are applied only after at most one factor remains.
                for j, (_, corners) in enumerate(tests[-2:]):
                    if j == 1 and w != 5:
                        continue
                    for x, y, z, b, *args in corners:
                        power, eta = args + [1, A - D][len(args):]
                        if d >= y and w >= z and a >= power:
                            # floor(bD) is the same conservative lower cutoff used
                            # in the strip debit. The primary has delta < 67A < p.
                            ints.append((int(b * D), ac.P if eta == A - D else 4 * D + 3 * eta + 2, x, 560))
                for z, aa, x, y, u, v, lo, hi, *_ in rows.values():
                    if (w, a) == (z, aa) and u <= d <= v:
                        ints.append((max(lo, d * D), hi, max(x, d, limit(d, w, a) + 1), y))
                ints.sort()
                for h in range(d, 561):
                    if cost(h, d, w, a) <= B:
                        peak = max(peak, (cost(h, d, w, a), f'direct {h} {d} {w} {a}'))
                        counts[0] += 1
                        continue
                    start = max(4 * D + 3, d * D)
                    for lo, hi, x, y in ints:
                        if x <= h <= y and lo <= start:
                            start = max(start, hi + 1)
                    if start > ac.P:
                        counts[1] += 1
                        continue
                    assert w == 5 and any(h <= x and d <= y for x, y in boxes), (h, d, w, a, start)
                    counts[2] += 1
    # Pair alternatives: exact degree-budget maximization for indices 3 and 4;
    # the (3,3) bound deliberately forgets the sharing, as in the predecessor.
    def small(h, d, w):
        return ac.cost(k, A, h, d, w) if 1 <= d <= h else 0
    pre = {}
    for h in range(561):
        for d in range(33):
            pre[h, d] = max(pre.get((h - 1, d), 0), pre.get((h, d - 1), 0), small(h, d, 3))
    pair = max(2 * pre[560, 32], max(small(h, d, 4) + pre[560 - h, 32 - d] for d in range(2, 33) for h in range(d, 561)))
    assert ordinary + pair <= B and ordinary <= B
    peak = max(peak, (ordinary + pair, 'pair'))
    assert sum(counts) == 117490
    if cost is direct_total and limit is direct_limit:
        assert counts == [56395, 61095, 0]
        assert peak == (154090623782345794713161385296339627039, 'direct 61 23 7 1')
    print('coverage direct/signed-or-uniform/box', counts, 'total', sum(counts))
    print('ordinary prefix', ordinary, 'pair', pair)
    print('largest complete bill', peak, 'spare', B - peak[0])
    return counts, peak


def controls():
    """Independent small lattice sums, and exhaustive abstract envelope checks."""
    @cache
    def compressed_endpoints(t, W, L, U):
        # Independent fiber compression of the suffix-coordinate band.
        answer = {}
        for lower in range(W + 1):
            points = {(x, y, z) for x in range(t + 1) for y in range(x + 1)
                      for z in range(min(y, L) + 1)
                      if lower <= x + y + z <= W and y + z <= U}
            for axis in (2, 1, 0):
                fibers = defaultdict(int)
                for r in points:
                    fibers[r[:axis] + r[axis + 1:]] += 1
                points = {r[:axis] + (v,) + r[axis:] for r, size in fibers.items()
                          for v in range(size)}
            for r in points:
                answer[r] = lower
        return answer

    count = 0
    for m, W, L, H, U in ((3, 4, 1, 11, 2), (5, 7, 2, 15, 3), (8, 9, 2, 20, 5)):
        raw = 0
        for l in range(L + 1):
            for j in range(W // 2 + 1):
                for i in range(W + 1):
                    I, x = i + 2 * j + 3 * l, i + j + l
                    if I > W or j + 2 * l > U:
                        continue
                    for s in range(m):
                        t = x + s
                        if t <= H:
                            gain = compressed_endpoints(t, W, L, U)[i, j, l] - j - 2 * l
                            raw += (H + 1 - t) * max(m - s - gain, 0)
        assert raw == prior.rankj(m, W, L, H, U)
        V = W + 2
        N = J = 0
        for l in range(L + 1):
            for j in range(W // 2 + 1):
                for i in range(W + 1):
                    if i + 2 * j + 3 * l > W or j + 2 * l > U:
                        continue
                    for t in range(i + j + l, V + 1):
                        N += H + 1 - t
                        J += t * (H + 1 - t)
        assert (N, J) == prior.popz(W, L, V, H, U)
        count += 1
    abstract = 0
    for prices in product(range(4), repeat=3):
        for removed in product(range(4), repeat=3):
            for s in range(3):
                entries = [s + sum(removed[j:]) for j in range(3)]
                upper = envelope = 0
                for v, e in zip(prices, entries, strict=True):
                    nxt = max(v, envelope)
                    upper += (nxt - envelope) * (e - s)
                    envelope = nxt
                assert dot(prices, removed) <= upper
                abstract += 1
    # Independently differentiate the volume polynomial term by term.
    def hessian(body, g, u):
        answer = 0
        for coefficient, powers in ((720, (1, 1, 3)), (-360, (0, 2, 3)),
                                    (-330, (1, 0, 4)), (85, (0, 0, 5))):
            for i in range(3):
                for j in range(3):
                    multiplicity = powers[i] * (powers[j] - int(i == j))
                    if not multiplicity:
                        continue
                    value = coefficient * multiplicity * g[i] * u[j]
                    for t in range(3):
                        value *= body[t] ** (powers[t] - int(t == i) - int(t == j))
                    answer += value
        return answer

    volume_checks = 0
    for body in ((12, 8, 5), (3620, 160, 66), (3346, 151, 60)):
        for g in c.hc.UNITS:
            for u in AUX:
                assert hessian(body, g, u) == c.hc.mixed5(body, g, u)
                volume_checks += 1
    # Stress the need to condition rather than silently omitting h=2:
    # direct coverage at h=273 stops at h=274 for the limiting profile.
    assert direct_limit(9, 6, 1) == 273
    assert direct_total(274, 9, 6, 1) > B
    print('controls', count, 'rank/population triples;', abstract, 'envelope instances;', volume_checks, 'mixed Hessians')


def main():
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--only', choices=('controls', 'uniform', 'coverage'))
    args = parser.parse_args()
    assert B == ac.P // 2**128
    assert n - A == 751541936 and prior.A - A == 35112
    if args.only in (None, 'controls'):
        controls()
    if args.only in (None, 'uniform'):
        tests, caps = uniform()
    else:
        tests = None
    if args.only in ('controls', 'uniform'):
        return
    rows = profiles()
    fees = []
    comparisons = 0
    critical = None
    if args.only is None:
        for name, row in rows.items():
            for z in ((2, 3) if row[:2] == (6, 1) else (None,)):
                count, boundary, fee = signed(name, row, z)
                comparisons += count
                critical = boundary or critical
                fees.append(fee)
        assert critical == (
            1923119686400017426032872920271969,
            2090955236926559821227161912400000,
            -527479851277910684445360841060831,
        )
        print('limiting numerator/denominator/one fewer mark', critical)
        assert comparisons == 15296
        print('signed comparisons', comparisons)
    else:
        tests, caps = uniform()
        for row in rows.values():
            w, a, _, y, _, dhi = row[:6]
            m, W, L, V, H, i, b = row[8:]
            fees.append(c.mixed(k, A, (y, max(dhi, w + 3), w), (H, V, W), a == 1))
    counts, peak = coverage(rows, tests, caps, fees)
    if args.only is None:
        print('PASS agreements', A, 'safe errors', n - A, 'first failure at least', n - A + 1)


if __name__ == '__main__':
    main()
