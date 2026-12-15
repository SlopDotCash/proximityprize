#!/usr/bin/env python3
"""Exact checks for translated Paley unions and the relative-map calculation."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def check_field(p, x, y, a, b):
    """Use ordered labels and modular arithmetic throughout."""
    def inv(t):
        return pow(t, -1, p)

    def union(left, right):
        return {(u + v) % p for u, v in product(left, right)}

    def chi(t):
        v = pow(t, (p - 1) // 2, p)
        return -1 if v == p - 1 else v

    def occupancy(parent, c, t):
        return sum((c * u + t) % p in parent for u in parent)

    u, v = union(a, x), union(b, y)
    check(len(x) * len(a) >= len(u) and len(y) * len(b) >= len(v), "sumsets")
    diff = Counter((i - j) % p for i, j in product(x, repeat=2))
    ratios = set(range(2, p))
    witness = {
        t: max(range(1, p), key=lambda d: diff[d] * diff[t*d % p] * diff[(1-t)*d % p])
        for t in ratios
    }
    incidences = set()
    for t, j, k in product(ratios, x, x):
        d = witness[t]
        pt = (inv(k), j*t*d % p)
        line = (j*d % p, j*k*(1-t)*d % p)
        check((pt[1] - line[0] + line[1]*pt[0]) % p == 0, "incidence")
        check(pt[1]*inv(line[0]) % p == t, "ratio")
        incidences.add((pt, line))
    check(len(incidences) == len(ratios)*len(x)**2, "incidence recovery")

    copies = [{s*(z-j) % p for z in u} for s, j in product(y, b)]
    pairs = Counter((z, w) for c in copies for z in c for w in c if z != w)
    slopes = Counter(t*inv(s) % p for s, t in product(y, repeat=2))
    exact = 0
    for c, t in product(slopes, range(p)):
        hits = occupancy(u, c, t)
        exact += slopes[c]*occupancy(b, c, t)*hits*(hits-1)
    check(sum(m*m for m in pairs.values()) == exact, "overlap")

    cols = {s*t % p for s, t in product(y, repeat=2)}
    gram = {(z, w): sum(chi((z-i)*(w-i)) for i in cols)
            for z, w in product(range(p), repeat=2) if z != w}
    check(sum(h*h for h in gram.values()) ==
          (p*p-2*p-1)*len(cols) + (3-p)*len(cols)**2, "off-diagonal moment")

    # Split the exact fourth trace into equal and distinct column pairs.
    for zset in copies:
        whole = sum(sum(chi((z-i)*(w-i)) for i in cols)**2
                    for z, w in product(zset, repeat=2))
        diag = sum((len(zset) - (i in zset))**2 for i in cols)
        distinct = sum(sum(chi((z-i)*(z-j)) for z in zset)**2
                       for i, j in product(cols, repeat=2) if i != j)
        check(whole == diag + distinct, "column separation")

    # Compare the relative-map energy to its expansion on four parent differences.
    maps = [(c, i, j) for c, i, j in product(slopes, b, b)
            if occupancy(b, c, (i-c*j) % p) == 1 and occupancy(u, c, (i-c*j) % p) >= 2]
    check(maps, "nonempty test")
    by_slope = {}
    counts = Counter()
    for m1, m2 in product(maps, repeat=2):
        c1, i1, j1 = m1
        c2, i2, j2 = m2
        slope = c2*inv(c1) % p
        shift = (i2-c2*j2-i1+c1*j1)*inv(c1) % p
        counts[slope, shift] += 1
        by_slope.setdefault(slope, []).append((m1, m2, shift))
    checked = collisions = 0
    for group in by_slope.values():
        for left, right in product(group, repeat=2):
            (c1, i1, j1), (c2, i2, j2), t1 = left
            (c3, i3, j3), (c4, i4, j4), t2 = right
            s = c1*inv(c3) % p
            eq = i2-i1-c2*(j2-j4)+c1*(j1-j3)-s*(i4-i3)
            check(c2 == s*c4 % p and (t1 == t2) == (eq % p == 0), "relative map")
            checked += 1
            collisions += t1 == t2
    check(collisions == sum(z*z for z in counts.values()), "relative energy")
    return checked, collisions


def check_powers():
    # T_* terms M^i n^j b^k in (10). First insert b <= L^3 / n^(11/3),
    # then L <= M <= sqrt(p). Compute the threshold from each result.
    powers = [
        (-1, 0, 0, Q(11, 32)),
        (Q(1, 2), -Q(1, 2), -Q(4, 3), Q(153, 418)),
        (Q(4, 9), -Q(7, 9), -Q(4, 9), Q(150, 409)),
        (Q(2, 3), -1, -Q(2, 3), Q(48, 131)),
    ]
    for i, j, k, target in powers:
        power_l = -6 + 3*(6+k)
        power_m = -2 + i
        power_n = 6 + j - Q(11, 3)*(6+k)
        check(power_l >= 0 and power_l + power_m >= 0 and power_n < 0, "orientation")
        check(-(1+Q(1, 2)*(power_m+power_l))/power_n == target, "threshold")
    check(max([Q(3, 16), Q(15, 41)] + [v[-1] for v in powers]) == Q(150, 409),
          "sixth-moment maximum")
    # Fourth trace in (16), with factors p^r M^i n^j b^k before F^4.
    bounds = []
    for r, i, j, k in [(0, 0, -2, 0), (2, -2, -4, 0), (1, -4, 0, 0),
                       (1, -Q(4, 3), -Q(2, 3), -Q(4, 3)),
                       (1, -Q(4, 3), -1, -Q(2, 3))]:
        power_l = -4 + 3*(4+k)
        power_n = 4 + j - Q(11, 3)*(4+k)
        check(power_l >= 0 and power_l + i >= 0 and power_n < 0, "fourth orientation")
        bounds.append(-(r + Q(1, 2)*(i+power_l))/power_n)
    check(bounds == [Q(6, 19), Q(15, 44), Q(9, 32), Q(21, 58), Q(30, 83)], "powers")
    check(max(bounds) < Q(15, 41), "fourth-moment maximum")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    check_powers()
    total = hits = 0
    for prime in (7, 11, 13, 17, 19):
        for width in (1, 2, 3):
            q, h = check_field(prime, {1, 2, 4}, {1, 2, 3}, {0, 2}, set(range(width)))
            total += q
            hits += h
    print(f"15 configurations, {total} slope-compatible quadruples, {hits} collisions")
    print("Incidences, overlaps, Gram moments, relative energies and exponents passed.")
