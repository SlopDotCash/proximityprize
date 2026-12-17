#!/usr/bin/env python3
"""Exact independent replay of the 1413 odd-characteristic full-row theorem.

No solver or imported campaign verifier. All checks use explicit errors and
remain active under python -O. The universal result is separately kernel proved.
"""

from itertools import combinations, product
from math import comb, isqrt
import argparse
import random


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def local_and_global():
    count, tight = 0, set()
    for s in range(5, 33):
        for lines in range(s * ((s - 1) // 2) // 3 + 1):
            if (s == 5 and lines > 2) or (s == 7 and lines > 6):
                continue
            for n in range(
                2, min(lines * (lines - 1), 3 * lines * ((s - 1) // 2 - 1)) + 1, 2
            ):
                if s == 9 and lines == 10 and n > 88:
                    continue
                t = max(8, comb(s - 1, 2), lines * (s - 3), (2 * n + 2) // 3)
                require(108 + 17 * n <= 27 * t, ("local price", s, lines, n, t))
                if 108 + 17 * n == 27 * t:
                    tight.add((s, lines, n, t))
                count += 1
    require(count == 1540187, ("local profile count", count))
    require(tight == {(9, 12, 108, 72)}, ("local equality", tight))
    # Exact bounded degree maximum on nine sites with 30 incidences.
    dp = {0: 0}
    for _ in range(9):
        nxt = {}
        for total, value in dp.items():
            for d in range(5):
                nxt[total + d] = max(nxt.get(total + d, -1), value + d * (d - 1))
        dp = nxt
    require(dp[30] == 86, "nine-site degree cap")
    maxima = []
    for lines in range(166):
        a, b = divmod(3 * lines, 32)
        nmin = (32 - b) * a * (a - 1) + b * a * (a + 1)
        exceptional = (87 * lines - 2 * nmin) // 3
        if exceptional < 0:
            continue
        cap = (27 * (4960 - lines + exceptional) - 17 * nmin) // 108
        maxima.append((cap, lines))
    require(max(m for m, _ in maxima) == 1413, "global integer optimization")
    print("PASS", count, "local profiles; sharp profile", tight, "; global cap 1413")


def steiner_census():
    triples = [frozenset(t) for t in combinations(range(7), 3)]
    all_pairs = frozenset(frozenset(p) for p in combinations(range(7), 2))
    pairs = {t: frozenset(frozenset(p) for p in combinations(t, 2)) for t in triples}
    owners = {p: [t for t in triples if p <= t] for p in all_pairs}
    systems = []

    def visit(uncovered, chosen):
        if not uncovered:
            systems.append(frozenset(chosen))
            return
        p = min(uncovered, key=lambda p: tuple(sorted(p)))
        for t in owners[p]:
            if pairs[t] <= uncovered:
                visit(uncovered - pairs[t], chosen + [t])

    visit(all_pairs, [])
    require(len(systems) == len(set(systems)) == 30, "seven-point Steiner census")
    canonical = [
        frozenset(t)
        for t in (
            (0, 1, 3),
            (0, 2, 4),
            (1, 2, 5),
            (0, 5, 6),
            (1, 4, 6),
            (2, 3, 6),
            (3, 4, 5),
        )
    ]
    for family in systems:
        if all(t in family for t in canonical[:3]):
            require(family == frozenset(canonical), "canonical completion")
    # Characteristic-two negative control: all seven binary projective points.
    pts = [x for x in product(range(2), repeat=3) if any(x)]
    lines = {
        frozenset(
            i for i, x in enumerate(pts) if sum(a * b for a, b in zip(x, n)) % 2 == 0
        )
        for n in pts
    }
    require(len(lines) == 7 and all(len(k) == 3 for k in lines), "Fano control")
    t, n = 35 - 7, 7 * 6
    require(108 + 17 * n > 27 * t, "odd-characteristic hypothesis is essential")
    # Characteristic-three positive control: the sharp nine-site affine plane.
    pts = list(product(range(3), repeat=2))
    lines = set()
    for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)):
        for c in range(3):
            lines.add(
                frozenset(
                    i for i, (x, y) in enumerate(pts) if (a * x + b * y - c) % 3 == 0
                )
            )
    t = comb(9, 3) - len(lines)
    n = sum(bool(k & h) for k in lines for h in lines if k != h)
    require((len(lines), t, n) == (12, 72, 108), "affine order-three control")
    require(108 + 17 * n == 27 * t, "sharp local constant")
    print(
        "PASS all 30 Steiner systems; Fano negative control; order-three equality control"
    )


def interpolate(xs, vals, i, j, p):
    b = (vals[j] - vals[i]) * pow((xs[j] - xs[i]) % p, -1, p) % p
    return (vals[i] - b * xs[i]) % p, b


def minor(xs, vals, t, p):
    i, j, k = t
    return (
        (xs[j] - xs[i]) * (vals[k] - vals[i]) - (xs[k] - xs[i]) * (vals[j] - vals[i])
    ) % p


def geometry(xs, u, v, p, name):
    require(len(xs) == len(set(xs)) == 32 and p % 2 == 1, "actual-row control domain")
    lines, planes, nonjoint = set(), set(), set()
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
    for t in combinations(range(32), 3):
        du, dv = minor(xs, u, t, p), minor(xs, v, t, p)
        if du == dv == 0:
            continue
        nonjoint.add(frozenset(t))
        vals = [(dv * a - du * b) % p for a, b in zip(u, v)]
        a, b = interpolate(xs, vals, t[0], t[1], p)
        planes.add(
            frozenset(k for k in range(32) if (a + b * xs[k] - vals[k]) % p == 0)
        )
    cores = {k for k in lines if len(k) == 3}
    selected = {s for s in planes if len(s) >= 4}
    total_t = total_n = total_r = 0
    used = set()
    for s in selected:
        local = {k for k in cores if k <= s}
        n = sum(bool(k & h) for k in local for h in local if k != h)
        triples = {frozenset(t) for t in combinations(s, 3)} & nonjoint
        require(not (used & triples), "full-plane triple partition")
        used |= triples
        t, r = len(triples), len(local) if len(s) == 4 else 0
        require(108 + 17 * n <= 27 * (t + r), ("actual local surplus", name))
        if len(s) == 7:
            require(len(local) <= 6, "actual Fano exclusion")
        if len(s) == 9 and len(local) == 10:
            require(n <= 88, "actual nine-site exclusion")
        total_t += t
        total_n += n
        total_r += r
    degree = [sum(i in k for k in cores) for i in range(32)]
    require(sum(degree) == 3 * len(cores), "degree incidence")
    require(total_n == sum(d * (d - 1) for d in degree), "ordered edge partition")
    require(total_t + len(cores) <= 4960, "triple budget")
    for k in cores:
        r = sum(k <= s and len(s) == 4 for s in selected)
        n = sum(k != h and bool(k & h) for h in cores)
        require(3 * r + 2 * n <= 87, "actual exterior exclusion")
    require(3 * total_r + 2 * total_n <= 87 * len(cores), "global collapse")
    require(len(selected) <= 1413, "actual plane bound")
    print(
        "PASS actual rows:",
        name,
        "; three-cores",
        len(cores),
        "; four-rich planes",
        len(selected),
    )


def controls():
    p, xs, rng = 1000003, list(range(32)), random.Random(202612171413)
    geometry(
        xs, [rng.randrange(p) for _ in xs], [rng.randrange(p) for _ in xs], p, "generic"
    )
    for sizes in ([3] * 10 + [2], [5, 4, 3, 2, 6, 7, 5]):
        u, v, offset = [0] * 32, [0] * 32, 0
        for size in sizes:
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for i in range(offset, offset + size):
                u[i], v[i] = (a + b * xs[i]) % p, (c + d * xs[i]) % p
            offset += size
        require(offset == 32, "partition size")
        geometry(xs, u, v, p, "full core partition " + str(sizes))
    u, v = [0] * 32, [0] * 32
    for j in range(15):
        b, d = rng.randrange(p), rng.randrange(p)
        for i in (2 * j + 1, 2 * j + 2):
            u[i], v[i] = b * xs[i] % p, d * xs[i] % p
    u[31], v[31] = rng.randrange(p), rng.randrange(p)
    geometry(xs, u, v, p, "fifteen concurrent three-cores")
    xyz = list(product(range(3), range(3), range(3))) + [
        (5 + i, 7 + i * i, 11 + i**3) for i in range(5)
    ]
    geometry(
        [a + 100 * b + 10000 * c for a, b, c in xyz],
        [b for _, b, _ in xyz],
        [c for _, _, c in xyz],
        p,
        "three-cube with five extra points",
    )


def endpoint():
    p, base = 1447227 * 2**118 + 1, 13
    require(1447227 == 3**4 * 17 * 1051, "odd factorization")
    for q in (3, 17, 1051):
        require(all(q % d for d in range(2, isqrt(q) + 1)), ("small prime", q))
    require(pow(base, p - 1, p) == 1, "Lucas full power")
    for q in (2, 3, 17, 1051):
        require(pow(base, (p - 1) // q, p) != 1, ("Lucas prime divisor", q))
    require(p // 2**128 == 1413 and p < 2**256 and p % 2, "field and budget")
    z = pow(base, (p - 1) // 32, p)
    require(z == 213025260915691205169672950937979167928145, "root constant")
    require(pow(z, 32, p) == 1 and pow(z, 16, p) != 1, "root order")
    xs = [pow(z, i, p) for i in range(32)]
    rng = random.Random(202612171413)
    u, v = [rng.randrange(p) for _ in xs], [x * x % p for x in xs]
    labels = set()
    for t in combinations(range(32), 3):
        det = minor(xs, v, t, p)
        require(det != 0, "nonjoint direction minor")
        label = -minor(xs, u, t, p) * pow(det, -1, p) % p
        require(label not in labels, "finite label collision")
        labels.add(label)
        vals = [(a + label * b) % p for a, b in zip(u, v)]
        a, b = interpolate(xs, vals, t[0], t[1], p)
        hits = {i for i in range(32) if (a + b * xs[i] - vals[i]) % p == 0}
        require(hits == set(t), "full three-hit support")
    require(len(labels) == 4960, "three-hit witness population")
    print("PASS complete Lucas certificate:", p, "; budget 1413; order 32")
    print(
        "PASS 4960 distinct finite labels; full three-hit supports; literal nonjointness"
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    local_and_global()
    steiner_census()
    controls()
    endpoint()
    print("PASS all exact checks; no production-length closure claimed")
