#!/usr/bin/env python3
"""Independent exact replay for the full-plane Lean bridge; standard library only.

Small-field controls below check identities, never transfer a production threshold.
No assertions, services, imported project scripts, or probabilistic primality claims.
"""

import argparse
from itertools import combinations
from math import comb
from fractions import Fraction
import random


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor_small(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def field_certificate(odd, base, budget):
    p = odd * 2**120 + 1
    factors = [2] + factor_small(odd)
    require(pow(base, p - 1, p) == 1, "Lucas full exponent failed")
    for ell in factors:
        require(pow(base, (p - 1) // ell, p) != 1, "Lucas order factor failed")
    require(p // 2**128 == budget and p < 2**256, "Field budget mismatch")
    g = pow(base, (p - 1) // 32, p)
    require(pow(g, 32, p) == 1 and pow(g, 16, p) != 1, "Order32 failed")
    xs = [pow(g, i, p) for i in range(32)]
    require(len(set(xs)) == 32, "Noninjective domain")
    return p, xs


def local_certificates():
    totals = []
    for r in (3, 4):
        count = 0
        equality = []
        for s in range(2 * r - 1, 33):
            m = (s - 1) // (r - 1)
            for lines in range(s * m // r + 1):
                if r == 3 and s == 5 and lines > 2:
                    continue
                nmax = min(lines * (lines - 1), r * lines * (m - 1))
                for edges in range(1, nmax + 1):
                    triples = max(
                        8 if r == 3 else 27,
                        (r * (r - 1) * (s - r) * lines + 5) // 6,
                        ((r - 1) ** 2 * edges + 5) // 6,
                    )
                    gap = (
                        7 * triples - 28 - 4 * edges
                        if r == 3
                        else 78 * triples - 624 - 113 * edges
                    )
                    require(
                        gap >= 0,
                        f"Local certificate failed: {r, s, lines, edges, triples}",
                    )
                    if gap == 0:
                        equality.append((s, lines, edges, triples))
                    count += 1
        totals.append((r, count, equality))
    require(totals[0][2] == [(7, 7, 42, 28)], "Fano equality changed")
    require(totals[1][2] == [(13, 13, 156, 234)], "Order3 plane equality changed")
    print("local integer profiles:", totals)


def global_certificates():
    for r, expected in ((3, 1419), (4, 705)):
        costs = []
        cap = comb(32, 2) // comb(r, 2)
        for lines in range(cap + 1):
            a, b = divmod(r * lines, 32)
            nmin = (32 - b) * a * (a - 1) + b * a * (a + 1)
            exceptional = (r * (32 - r) * lines - (r - 1) * nmin) // r
            if exceptional < 0:
                continue
            if r == 3:
                upper = (
                    Fraction(4960 - lines + exceptional) - Fraction(4, 7) * nmin
                ) // 4
            else:
                upper = (
                    Fraction(4960 - 4 * lines + 2 * exceptional)
                    - Fraction(113, 78) * nmin
                ) // 8
            costs.append((upper, lines))
        maximum = max(x[0] for x in costs)
        require(maximum == expected, "Global count mismatch")
        print("global count:", r, maximum, [lines for m, lines in costs if m == maximum])


def interpolate_pair(xs, vals, i, j, p):
    slope = (vals[j] - vals[i]) * pow((xs[j] - xs[i]) % p, -1, p) % p
    return (vals[i] - slope * xs[i]) % p, slope


def obstruction(xs, vals, ijk, p):
    i, j, k = ijk
    return (
        (xs[j] - xs[i]) * (vals[k] - vals[i]) - (xs[k] - xs[i]) * (vals[j] - vals[i])
    ) % p


def geometry(xs, u, v, p, label):
    n = len(xs)
    all_triples = list(combinations(range(n), 3))
    lines = set()
    for i, j in combinations(range(n), 2):
        a, b = interpolate_pair(xs, u, i, j, p)
        c, d = interpolate_pair(xs, v, i, j, p)
        lines.add(
            frozenset(
                k
                for k in range(n)
                if (a + b * xs[k] - u[k]) % p == 0 and (c + d * xs[k] - v[k]) % p == 0
            )
        )
    planes = set()
    nonjoint = set()
    for ijk in all_triples:
        ou, ov = obstruction(xs, u, ijk, p), obstruction(xs, v, ijk, p)
        if ou == ov == 0:
            continue
        nonjoint.add(frozenset(ijk))
        a, b = ov, -ou % p
        folded = [(a * x + b * y) % p for x, y in zip(u, v)]
        c, d = interpolate_pair(xs, folded, ijk[0], ijk[1], p)
        planes.add(
            frozenset(k for k in range(n) if (c + d * xs[k] - folded[k]) % p == 0)
        )
    ownership = {}
    for S in planes:
        for T in combinations(S, 3):
            T = frozenset(T)
            if T in nonjoint:
                require(T not in ownership, "Nonjoint triple has two plane owners")
                ownership[T] = S
    require(set(ownership) == nonjoint, "Missing plane owner")
    for r in (3, 4):
        L = {K for K in lines if len(K) == r}
        E = [(K, H) for K in L for H in L if K != H and K & H]
        selected = [S for S in planes if len(S) >= r + 1]
        totalT = totalN = totalR = 0
        for S in selected:
            LS = {K for K in L if K <= S}
            N = sum(1 for K in LS for H in LS if K != H and K & H)
            T = sum(frozenset(t) in nonjoint for t in combinations(S, 3))
            R = len(LS) if len(S) == r + 1 else 0
            require((r - 1) ** 2 * N <= 6 * T, "Anchor flag injection failed")
            require(
                r * (r - 1) * (len(S) - r) * len(LS) <= 6 * T,
                "Pair flag injection failed",
            )
            m = (len(S) - 1) // (r - 1)
            require(r * len(LS) <= len(S) * m, "Population bound failed")
            require(N <= r * len(LS) * (m - 1), "Local star bound failed")
            if N:
                require(T >= (8 if r == 3 else 27), "Two-core supply failed")
            if r == 3:
                require(28 + 4 * N <= 7 * T + 7 * R, "Four-rich surplus failed")
            else:
                require(624 + 113 * N <= 78 * T + 156 * R, "Five-rich surplus failed")
            totalT += T
            totalN += N
            totalR += R
        require(totalN == len(E), "Unselected plane edges were lost")
        require(totalT + comb(r, 3) * len(L) <= comb(n, 3), "Triple resource failed")
        for K in L:
            neigh = sum(K != H and bool(K & H) for H in L)
            exc = sum(len(S) == r + 1 and K <= S for S in selected)
            require(r * exc + (r - 1) * neigh <= r * (n - r), "Core exclusion failed")
        require(
            r * totalR + (r - 1) * totalN <= r * (n - r) * len(L), "Collapse sum failed"
        )
        require(len(selected) <= (1419 if r == 3 else 705), "Plane count failed")
    print("actual geometry:", label, "lines", len(lines), "planes", len(planes))


def geometry_controls(p, xs):
    rng = random.Random(202612170610)
    u = [rng.randrange(p) for _ in xs]
    v = [rng.randrange(p) for _ in xs]
    geometry(xs, u, v, p, "generic")
    for sizes in ([4] * 8, [3] * 10 + [2], [5, 4, 3, 2, 6, 7, 5]):
        u, v, offset = [0] * 32, [0] * 32, 0
        for size in sizes:
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for i in range(offset, offset + size):
                u[i], v[i] = (a + b * xs[i]) % p, (c + d * xs[i]) % p
            offset += size
        require(offset == 32, "Bad control partition")
        geometry(xs, u, v, p, "disjoint cores " + str(sizes))
    u, v = [0] * 32, [0] * 32
    for group in range(10):
        b, d = rng.randrange(p), rng.randrange(p)
        for i in range(1 + 3 * group, 4 + 3 * group):
            u[i], v[i] = b * (xs[i] - xs[0]) % p, d * (xs[i] - xs[0]) % p
    u[31], v[31] = rng.randrange(p), rng.randrange(p)
    geometry(xs, u, v, p, "ten intersecting four-cores")


def mul_linear(coeffs, root, p):
    out = [0] * (len(coeffs) + 1)
    for j, a in enumerate(coeffs):
        out[j] = (out[j] - root * a) % p
        out[j + 1] = (out[j + 1] + a) % p
    return out


def four_hit_witness(p, xs):
    supports = [T for T in combinations(range(32), 4) if sum(T) % 32 == 2]
    require(len(supports) == 1128, "Wrong product fiber")
    constant = xs[2]
    messages = []
    for T in supports:
        coeff = [1]
        for i in T:
            coeff = mul_linear(coeff, xs[i], p)
        require(coeff[0] == constant and coeff[4] == 1, "Wrong locator coefficients")
        messages.append(tuple(-coeff[j] % p for j in (1, 2, 3)))
    require(len(set(messages)) == 1128, "Repeated quadratic messages")
    for anchor in range(2, 34):
        if anchor in xs:
            continue
        values = [(a + b * anchor + c * anchor * anchor) % p for a, b, c in messages]
        if len(set(values)) == 1128:
            break
    else:
        raise RuntimeError("Bounded exact anchor search failed")
    inverses = [pow((x - anchor) % p, -1, p) for x in xs]
    y = [(x**4 + constant) * pow(x, -1, p) % p for x in xs]
    u = [yy * vv % p for yy, vv in zip(y, inverses)]
    for T, (a, b, c), value in zip(supports, messages, values):
        label = -value % p
        intercept = (b + c * anchor) % p
        for i in T:
            require(
                (u[i] + label * inverses[i] - intercept - c * xs[i]) % p == 0,
                "Folded affine decoder failed",
            )
        require(obstruction(xs, inverses, T[:3], p) != 0, "Joint direction found")
    print("four-hit witness:1128 distinct literal nonjoint labels; anchor", anchor)


def three_hit_witness(p, xs):
    rng = random.Random(202612170619)
    u = [rng.randrange(p) for _ in xs]
    v = [x * x % p for x in xs]
    labels = set()
    for T in combinations(range(32), 3):
        ov = obstruction(xs, v, T, p)
        require(ov != 0, "Quadratic direction fits a triple")
        z = -obstruction(xs, u, T, p) * pow(ov, -1, p) % p
        require(z not in labels, "Triple label collision")
        labels.add(z)
        folded = [(a + z * b) % p for a, b in zip(u, v)]
        a, b = interpolate_pair(xs, folded, T[0], T[1], p)
        require(
            all((a + b * xs[i] - folded[i]) % p == 0 for i in T),
            "Triple affine fit failed",
        )
    require(len(labels) == 4960, "Wrong triple label count")
    print("three-hit witness:4960 distinct literal nonjoint labels")


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    local_certificates()
    global_certificates()
    p705, x705 = field_certificate(180717, 7, 705)
    p1419, x1419 = field_certificate(363295, 3, 1419)
    print("certified fields:", p705, p1419)
    geometry_controls(p705, x705)
    four_hit_witness(p705, x705)
    three_hit_witness(p1419, x1419)
    print(
        "PASS: exact arithmetic, actual full-plane identities, and large-field witnesses"
    )


if __name__ == "__main__":
    main()
