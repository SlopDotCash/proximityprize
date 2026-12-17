#!/usr/bin/env python3
"""Exact independent replay of the length-16 cap-74 full-plane kernel theorem.

Standard library only; all checks survive python -O. The exhaustive local
relaxation complements, and does not replace, the row-level Lean theorem.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
import argparse
import random


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def pencil_certificate():
    count = 0
    tight = set()
    for s in range(6, 17):
        m = (s - 1) // 3
        for lines in range(s * m // 4 + 1):
            for w in range(s + 1):
                if not (w <= 4 * lines <= w * m):
                    continue
                lo = max([0] + [8 * a * lines - a * (a + 1) * w for a in range(6)])
                hi = min(lines * (lines - 1), 4 * lines * (m - 1))
                for n in range(lo, hi + 1):
                    t = max(comb(s - 1, 2), 2 * (s - 4) * lines, (3 * n + 1) // 2)
                    h = 4 * lines - w
                    surplus = 13 * t + 30 * lines * (s - 4) - 108 - 77 * h
                    require(surplus >= 0, ("large-plane price", s, lines, w, n, t))
                    if surplus == 0:
                        tight.add((s, lines, w, n, t))
                    count += 1
    for t in range(11):
        for a in range(11):
            for b in range(2):
                if t + 2 * b >= 8 and t + a + 4 * b >= 10:
                    require(108 <= 13 * t + 2 * a + 30 * b, ("five price", t, a, b))
    bound = Fraction(13 * comb(16, 3) + 77 * 16, 108)
    require(bound == Fraction(2128, 27) and bound // 1 == 78, "global rounding")
    print(
        "PASS local profiles:",
        count,
        "; tight:",
        sorted(tight),
        "; cap:",
        bound,
        "-> 78",
    )


def mixed_certificate():
    count = 0
    for s in range(6, 17):
        m = (s - 1) // 3
        for b in range(s * m // 4 + 1):
            for w in range(s + 1):
                if not (w <= 4 * b <= w * m):
                    continue
                lo = max([0] + [8 * c * b - c * (c + 1) * w for c in range(6)])
                hi = min(b * (b - 1), 4 * b * (m - 1))
                if lo > hi:
                    continue
                for a in range((comb(s, 2) - 6 * b) // 3 + 1):
                    # T and E use their adverse endpoints. Increasing N or T
                    # or decreasing E only improves the price.
                    t = max(
                        comb(s - 1, 2), (s - 3) * a, 2 * (s - 4) * b, (3 * lo + 1) // 2
                    )
                    e, h = a * b, 4 * b - w
                    require(
                        48 + 49 * h + 7 * e
                        <= 5 * t + 2 * a * (s - 3) + 18 * b * (s - 4),
                        ("mixed price", s, a, b, w, lo, e, t),
                    )
                    count += 1
    require(count == 4618, ("mixed profile count", count))
    for a in range(8):
        for b in range(6):
            require(
                7 * a + 49 * b <= 49 * max(b - 1, 0) + 7 * a * b + 49,
                ("mixed site price", a, b),
            )
    for t in range(11):
        for a in range(11):
            for b in range(2):
                if t + 2 * b >= 8 and t + a + 4 * b >= 10:
                    require(48 <= 5 * t + 4 * a + 18 * b, ("mixed five price", t, a, b))
    bound = Fraction(5 * 560 + 49 * 16, 48)
    require(bound == Fraction(224, 3) and bound // 1 == 74, "mixed global rounding")
    print("PASS 4618 mixed profiles and point prices; universal cap:", bound, "-> 74")


def prime_and_grid():
    odd, exponent, base = 19027, 120, 3
    p = odd * 2**exponent + 1
    for q in (53, 359):
        require(
            q >= 2 and all(q % d for d in range(2, isqrt(q) + 1)), ("small prime", q)
        )
    require(odd == 53 * 359, "factorization")
    require(pow(base, p - 1, p) == 1, "Lucas full power")
    for q in (2, 53, 359):
        require(pow(base, (p - 1) // q, p) != 1, ("Lucas prime divisor", q))
    # These are the complete Lucas order hypotheses, not a probable-prime test.
    require(p // 2**128 == 74 and p < 2**256, "budget and field range")
    z = pow(base, (p - 1) // 16, p)
    require(z == 21406346321663644737141767503162483986978, "generator constant")
    require(pow(z, 16, p) == 1 and pow(z, 8, p) != 1, "primitive root")
    xs = [pow(z, i, p) for i in range(16)]
    require(len(set(xs)) == 16, "injective subgroup")
    print("PASS complete Lucas certificate:", p, "; budget 74; order 16")
    return p, xs


def interpolate(xs, vals, i, j, p):
    b = (vals[j] - vals[i]) * pow((xs[j] - xs[i]) % p, -1, p) % p
    return (vals[i] - b * xs[i]) % p, b


def minor(xs, vals, triple, p):
    i, j, k = triple
    return (
        (xs[j] - xs[i]) * (vals[k] - vals[i]) - (xs[k] - xs[i]) * (vals[j] - vals[i])
    ) % p


def geometry(xs, u, v, p, name):
    require(len(xs) == 16 and len(set(xs)) == 16, "control grid")
    lines = set()
    for i, j in combinations(range(16), 2):
        a, b = interpolate(xs, u, i, j, p)
        c, d = interpolate(xs, v, i, j, p)
        lines.add(
            frozenset(
                k
                for k in range(16)
                if (a + b * xs[k] - u[k]) % p == 0 and (c + d * xs[k] - v[k]) % p == 0
            )
        )
    nonjoint, planes = set(), set()
    for triple in combinations(range(16), 3):
        du, dv = minor(xs, u, triple, p), minor(xs, v, triple, p)
        if du == dv == 0:
            continue
        nonjoint.add(frozenset(triple))
        fold = [(dv * a - du * b) % p for a, b in zip(u, v)]
        a, b = interpolate(xs, fold, triple[0], triple[1], p)
        planes.add(
            frozenset(k for k in range(16) if (a + b * xs[k] - fold[k]) % p == 0)
        )
    cores3 = {k for k in lines if len(k) == 3}
    cores4 = {k for k in lines if len(k) == 4}
    degrees = [sum(i in k for k in cores4) for i in range(16)]
    selected = {s for s in planes if len(s) >= 5}
    total_t = total_h = total_c3 = total_c4 = total_e = 0
    used = set()
    for s in selected:
        local3 = {k for k in cores3 if k <= s}
        local4 = {k for k in cores4 if k <= s}
        covered = set().union(*local4) if local4 else set()
        h = 4 * len(local4) - len(covered)
        triples = {frozenset(t) for t in combinations(s, 3)} & nonjoint
        require(not (used & triples), "nonjoint triple ownership")
        used |= triples
        t = len(triples)
        c3, c4 = len(local3) * (len(s) - 3), len(local4) * (len(s) - 4)
        e = sum(bool(k & j) for k in local3 for j in local4)
        require(108 + 77 * h <= 13 * t + c3 + 30 * c4, ("pencil local price", name, s))
        require(
            48 + 49 * h + 7 * e <= 5 * t + 2 * c3 + 18 * c4,
            ("mixed local price", name, s),
        )
        total_e += e
        if len(s) == 5:
            require(10 <= t + len(local3) + 4 * len(local4), "five-site mixed resource")
            require(t + 2 * len(local4) >= 8 and h == 0, "five-site incidence")
        total_t += t
        total_h += h
        total_c3 += c3
        total_c4 += c4
    require(total_h >= sum(max(d - 1, 0) for d in degrees), "anchored cover")
    require(total_t + len(cores3) + 4 * len(cores4) <= 560, "mixed triple resource")
    require(total_c3 <= 13 * len(cores3), "three-core pencil resource")
    require(total_c4 <= 12 * len(cores4), "four-core pencil resource")
    for r, cores in ((3, cores3), (4, cores4)):
        for k in cores:
            extras = [s - k for s in selected if k <= s]
            union = set().union(*extras) if extras else set()
            require(
                sum(map(len, extras)) == len(union) <= 16 - r,
                "exterior pencil injectivity",
            )
    require(
        total_e
        == sum(
            sum(i in k for k in cores3) * sum(i in k for k in cores4) for i in range(16)
        ),
        "mixed edge partition and received-site count",
    )
    require(48 * len(selected) <= 3584 and len(selected) <= 74, "actual plane count")
    print(
        "PASS actual rows:",
        name,
        "; cores",
        (len(cores3), len(cores4)),
        "; planes",
        len(selected),
    )


def controls():
    p = 1000003
    xs = list(range(16))
    rng = random.Random(2026121710)
    geometry(
        xs, [rng.randrange(p) for _ in xs], [rng.randrange(p) for _ in xs], p, "generic"
    )
    for sizes in ([4] * 4, [3, 3, 3, 3, 4]):
        u, v, offset = [0] * 16, [0] * 16, 0
        for size in sizes:
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for i in range(offset, offset + size):
                u[i], v[i] = (a + b * xs[i]) % p, (c + d * xs[i]) % p
            offset += size
        require(offset == 16, "control size")
        geometry(xs, u, v, p, "full core partition " + str(sizes))
    u, v = [0] * 16, [0] * 16
    for j in range(5):
        b, d = rng.randrange(p), rng.randrange(p)
        for i in range(3 * j + 1, 3 * j + 4):
            u[i], v[i] = b * xs[i] % p, d * xs[i] % p
    geometry(xs, u, v, p, "five concurrent full four-cores")
    xyz = list(product(range(4), range(2), range(2)))
    geometry(
        [a + 10 * b + 100 * c for a, b, c in xyz],
        [b for _, b, _ in xyz],
        [c for _, _, c in xyz],
        p,
        "four by two by two",
    )
    u, v = [0] * 16, [0] * 16
    for indices in ((1, 2, 3), (4, 5, 6), (7, 8), (9, 10)):
        b, d = rng.randrange(p), rng.randrange(p)
        for i in indices:
            u[i], v[i] = b * xs[i] % p, d * xs[i] % p
    for i in range(11, 16):
        u[i], v[i] = rng.randrange(p), rng.randrange(p)
    geometry(xs, u, v, p, "mixed concurrent three- and four-cores")


def witness(p, xs):
    supports = [t for t in combinations(range(16), 4) if sum(t) % 16 == 2]
    require(len(supports) == 116, "four-subset fiber")
    messages = []
    for t in supports:
        coeffs = [1]
        for i in t:
            out = [0] * (len(coeffs) + 1)
            for j, a in enumerate(coeffs):
                out[j] = (out[j] - xs[i] * a) % p
                out[j + 1] = (out[j + 1] + a) % p
            coeffs = out
        require(coeffs[0] == xs[2], "common locator constant")
        messages.append(tuple(-coeffs[j] % p for j in (1, 2, 3)))
    anchor = 2
    require(anchor not in xs, "off-grid anchor")
    values = [(a + b * anchor + c * anchor**2) % p for a, b, c in messages]
    require(len(set(values)) == 116, "distinct finite labels")
    v = [pow((x - anchor) % p, -1, p) for x in xs]
    u = [(x**4 + xs[2]) * pow(x, -1, p) * vi % p for x, vi in zip(xs, v)]
    for support, (_, b, c), value in zip(supports, messages, values):
        z = -value % p
        hits = {
            i
            for i in range(16)
            if (u[i] + z * v[i] - b - c * anchor - c * xs[i]) % p == 0
        }
        require(hits == set(support), "full four-hit support")
        require(minor(xs, v, support[:3], p) != 0, "literal nonjointness")
    print(
        "PASS 116 distinct finite labels; full four-hit supports; nonjoint direction minors"
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    pencil_certificate()
    mixed_certificate()
    controls()
    prime, grid = prime_and_grid()
    witness(prime, grid)
    print("PASS all exact checks; no production-length closure claimed")
