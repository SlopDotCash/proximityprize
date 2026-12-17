#!/usr/bin/env python3
"""Exact independent replay of the 686 and 672 full-plane kernel certificates.

Standard library only; all checks survive python -O. The exhaustive local
relaxation complements, and does not replace, the row-level Lean theorem.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod
import argparse
import random


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def local_certificate():
    count = 0
    tight = set()
    sharp = 0
    for s in range(6, 33):
        m = (s - 1) // 3
        for lines in range(s * m // 4 + 1):
            for w in range(s + 1):
                if not (w <= 4 * lines <= w * m):
                    continue
                lower = max([0] + [8 * a * lines - a * (a + 1) * w for a in range(11)])
                upper = min(lines * (lines - 1), 4 * lines * (m - 1))
                for n in range(lower, upper + 1):
                    t = max(comb(s - 1, 2), 2 * (s - 4) * lines, (3 * n + 1) // 2)
                    h = 4 * lines - w
                    surplus = 156 * t + 312 * lines * (s - 4) - 1248 - 1652 * h - 47 * n
                    require(surplus >= 0, ("local price", s, lines, w, n, t))
                    if surplus == 0:
                        tight.add((s, lines, w, n, t))
                    count += 1
                    if s == 13 and lines > 10:
                        continue
                    if comb(s - 5, 2) < 3 * lines:
                        t = max(t, (3 * comb(s, 3) - comb(s, 2) - 6 * lines + 2) // 3)
                    require(
                        8 + 13 * h <= t + 2 * lines * (s - 4),
                        ("sharp price", s, lines, w, n, t),
                    )
                    sharp += 1
    require(count == 1216459, ("profile count", count))
    require(tight == {(13, 13, 13, 156, 234)}, ("tight local profiles", tight))
    for d in range(11):
        require(
            2028 * d <= 1652 * max(d - 1, 0) + 47 * d * (d - 1) + 2592,
            ("site price", d),
        )
    bound = Fraction(156 * 4960 + 32 * 2592, 1248)
    require(bound == Fraction(8924, 13) and bound // 1 == 686, "global rounding")
    require((4960 + 13 * 32) // 8 == 672 and sharp > 0, "sharp global bound")
    require(3**86 < 672 * 2**128 and 3**87 >= 686 * 2**128, "characteristic three")
    print("PASS strengthened profiles outside characteristic three:", sharp, "cap 672")
    print("PASS local profiles:", count, "; universal cap:", bound, "-> 686")


def prime_and_grid(factors, budget, generator):
    odd, exponent, base = prod(factors), 118, 3
    p = odd * 2**exponent + 1
    for q in factors:
        require(
            q >= 2 and all(q % d for d in range(2, isqrt(q) + 1)), ("small prime", q)
        )
    require(pow(base, p - 1, p) == 1, "Lucas full power")
    for q in (2, *factors):
        require(pow(base, (p - 1) // q, p) != 1, ("Lucas prime divisor", q))
    # These are the complete Lucas order hypotheses, not a probable-prime test.
    require(p // 2**128 == budget and p < 2**256, "budget and field range")
    z = pow(base, (p - 1) // 32, p)
    require(z == generator, "generator constant")
    require(pow(z, 32, p) == 1 and pow(z, 16, p) != 1, "primitive root")
    xs = [pow(z, i, p) for i in range(32)]
    require(len(set(xs)) == 32, "injective subgroup")
    print("PASS complete Lucas certificate:", p, "budget", budget, "order 32")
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
    require(len(xs) == 32 and len(set(xs)) == 32, "control grid")
    lines = set()
    for i, j in combinations(range(32), 2):
        a, b = interpolate(xs, u, i, j, p)
        c, d = interpolate(xs, v, i, j, p)
        lines.add(
            frozenset(
                k
                for k in range(32)
                if (a + b * xs[k] - u[k]) % p == 0 and (c + d * xs[k] - v[k]) % p == 0
            )
        )
    nonjoint, planes = set(), set()
    for triple in combinations(range(32), 3):
        du, dv = minor(xs, u, triple, p), minor(xs, v, triple, p)
        if du == dv == 0:
            continue
        nonjoint.add(frozenset(triple))
        fold = [(dv * a - du * b) % p for a, b in zip(u, v)]
        a, b = interpolate(xs, fold, triple[0], triple[1], p)
        planes.add(
            frozenset(k for k in range(32) if (a + b * xs[k] - fold[k]) % p == 0)
        )
    cores = {k for k in lines if len(k) == 4}
    degrees = [sum(i in k for k in cores) for i in range(32)]
    global_n = sum(d * (d - 1) for d in degrees)
    selected = {s for s in planes if len(s) >= 5}
    total_t = total_h = total_n = total_c = 0
    used = set()
    for s in selected:
        local = {k for k in cores if k <= s}
        covered = set().union(*local) if local else set()
        h = 4 * len(local) - len(covered)
        n = sum(bool(k & j) for k in local for j in local if k != j)
        triples = {frozenset(t) for t in combinations(s, 3)} & nonjoint
        require(not (used & triples), "nonjoint triple ownership")
        used |= triples
        t, c = len(triples), len(local) * (len(s) - 4)
        require(
            1248 + 1652 * h + 47 * n <= 156 * t + 312 * c, ("actual local price", name)
        )
        require(2 * (len(s) - 4) * len(local) <= t, "pair flags")
        require(3 * n <= 2 * t, "anchor flags")
        for a in range(11):
            require(
                8 * a * len(local) <= n + a * (a + 1) * len(covered), "covered tangent"
            )
        total_t += t
        total_h += h
        total_n += n
        total_c += c
    require(total_n == global_n, "all intersection planes included")
    require(total_h >= sum(max(d - 1, 0) for d in degrees), "anchored cover")
    require(total_t + 4 * len(cores) <= 4960, "triple resource")
    require(total_c <= 28 * len(cores), "pencil resource")
    for k in cores:
        extras = [s - k for s in selected if k <= s]
        union = set().union(*extras) if extras else set()
        require(
            sum(map(len, extras)) == len(union) <= 28, "exterior pencil injectivity"
        )
    require(len(selected) <= 686, "actual plane count")
    print(
        "PASS actual rows:",
        name,
        "; four-cores",
        len(cores),
        "; five-rich planes",
        len(selected),
    )


def controls():
    p = 1000003
    xs = list(range(32))
    rng = random.Random(2026121710)
    geometry(
        xs, [rng.randrange(p) for _ in xs], [rng.randrange(p) for _ in xs], p, "generic"
    )
    for sizes in ([4] * 8, [5, 4, 3, 2, 6, 7, 5]):
        u, v, offset = [0] * 32, [0] * 32, 0
        for size in sizes:
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for i in range(offset, offset + size):
                u[i], v[i] = (a + b * xs[i]) % p, (c + d * xs[i]) % p
            offset += size
        require(offset == 32, "control size")
        geometry(xs, u, v, p, "full core partition " + str(sizes))
    u, v = [0] * 32, [0] * 32
    for j in range(10):
        b, d = rng.randrange(p), rng.randrange(p)
        for i in range(3 * j + 1, 3 * j + 4):
            u[i], v[i] = b * xs[i] % p, d * xs[i] % p
    u[31], v[31] = rng.randrange(p), rng.randrange(p)
    geometry(xs, u, v, p, "ten concurrent full four-cores")
    xyz = list(product(range(4), range(4), range(2)))
    geometry(
        [a + 10 * b + 100 * c for a, b, c in xyz],
        [b for _, b, _ in xyz],
        [c for _, _, c in xyz],
        p,
        "four by four by two",
    )


def characteristic_three_control():
    points = [
        v
        for v in product(range(3), repeat=3)
        if any(v) and next(x for x in v if x) == 1
    ]
    lines = {
        frozenset(
            i for i, v in enumerate(points) if sum(a * b for a, b in zip(v, c)) % 3 == 0
        )
        for c in points
    }
    require(
        len(points) == len(lines) == 13 and all(len(k) == 4 for k in lines),
        "PG2(3) size",
    )
    t = comb(13, 3) - sum(comb(len(k), 3) for k in lines)
    n = sum(bool(k & h) for k in lines for h in lines if k != h)
    h = 4 * 13 - 13
    require((t, n) == (234, 156), "PG2(3) triples or edges")
    require(1248 + 1652 * h + 47 * n == 156 * t + 312 * 13 * 9, "local sharpness")
    require(8 + 13 * h > t + 2 * 13 * 9, "characteristic-three negative control")
    print("PASS characteristic-three equality and negative control")


def witness(p, xs):
    supports = [t for t in combinations(range(32), 4) if sum(t) % 32 == 2]
    require(len(supports) == 1128, "four-subset fiber")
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
    require(len(set(values)) == 1128, "distinct finite labels")
    v = [pow((x - anchor) % p, -1, p) for x in xs]
    u = [(x**4 + xs[2]) * pow(x, -1, p) * vi % p for x, vi in zip(xs, v)]
    for support, (_, b, c), value in zip(supports, messages, values):
        z = -value % p
        hits = {
            i
            for i in range(32)
            if (u[i] + z * v[i] - b - c * anchor - c * xs[i]) % p == 0
        }
        require(hits == set(support), "full four-hit support")
        require(minor(xs, v, support[:3], p) != 0, "literal nonjointness")
    print(
        "PASS 1128 distinct finite labels; full four-hit supports; nonjoint direction minors"
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    local_certificate()
    characteristic_three_control()
    controls()
    witness(
        *prime_and_grid((5, 67, 2099), 686, 112954792251879878947479842124703036565852)
    )
    witness(*prime_and_grid((688147,), 672, 14019090853166627249017992706499909897808))
    print("PASS all exact checks; no production-length closure claimed")
