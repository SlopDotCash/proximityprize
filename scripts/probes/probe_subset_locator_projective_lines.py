#!/usr/bin/env python3
"""Exact line sections of three-anchor subset-locator points."""

import argparse
import itertools
import random
from collections import defaultdict


def normalize(v, p):
    for x in v:
        if x % p:
            z = pow(x % p, p - 2, p)
            return tuple(y * z % p for y in v)
    raise ValueError("zero vector")


def locator_point(subset, anchors, p):
    values = []
    for a in anchors:
        value = 1
        for x in subset:
            value = value * (a - x) % p
        values.append(value)
    return normalize(values, p)


def cross(x, y, p):
    return normalize((
        x[1] * y[2] - x[2] * y[1],
        x[2] * y[0] - x[0] * y[2],
        x[0] * y[1] - x[1] * y[0]), p)


def census(p, domain, anchors_i, petal_i, block_size):
    anchors = [domain[i] for i in anchors_i]
    point_blocks = defaultdict(list)
    for subset_i in itertools.combinations(petal_i, block_size):
        point = locator_point([domain[i] for i in subset_i], anchors, p)
        point_blocks[point].append(subset_i)
    points = list(point_blocks)
    lines = defaultdict(set)
    for i, x in enumerate(points):
        for j in range(i + 1, len(points)):
            line = cross(x, points[j], p)
            lines[line].update((i, j))
    best_line, ids = max(lines.items(), key=lambda item: len(item[1]))
    multiplicity = max(map(len, point_blocks.values()))
    return len(points), multiplicity, len(ids), best_line, [points[i] for i in ids]


def _is_prime(p):
    if p < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if p % q == 0:
            return p == q
    d, s = p - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def _validate(p, n, generator, trials):
    # The census is over mu_n in F_p at rate 1/4 (n = 4k).  Without these
    # checks (p - 1) // n truncates or zeta has smaller order, the domain
    # repeats points, and the line census describes that repeated multiset
    # while still being labelled with the requested n.
    if not _is_prime(p):
        raise ValueError("p must be prime")
    if n < 12 or n % 4:
        raise ValueError("n must be a multiple of 4 at least 12")
    if (p - 1) % n:
        raise ValueError("n must divide p - 1")
    if not 1 <= generator < p:
        raise ValueError("generator must lie in 1..p-1")
    if trials < 1:
        raise ValueError("trials must be positive")
    zeta = pow(generator, (p - 1) // n, p)
    m, q = n, 2
    while q * q <= m:
        if m % q == 0:
            if pow(zeta, n // q, p) == 1:
                raise ValueError("generator does not yield a primitive n-th root of unity")
            while m % q == 0:
                m //= q
        q += 1
    if m > 1 and pow(zeta, n // m, p) == 1:
        raise ValueError("generator does not yield a primitive n-th root of unity")
    return zeta


def run(p, n, generator, trials, seed):
    zeta = _validate(p, n, generator, trials)
    domain = [pow(zeta, i, p) for i in range(n)]
    k = n // 4
    petal_size = 2 * k - 3
    rng = random.Random(seed)
    best = None
    for trial in range(trials):
        indices = list(range(n))
        rng.shuffle(indices)
        anchors_i = indices[:3]
        petal_i = indices[3 : 3 + petal_size]
        result = census(p, domain, anchors_i, petal_i, k - 1)
        record = (result[2], anchors_i, petal_i, result)
        if best is None or record[0] > best[0]:
            best = record
            print(
                f"trial={trial} best_line={record[0]} distinct_points={result[0]} "
                f"max_point_multiplicity={result[1]} n={n} k={k} target4k={4*k} "
                f"anchors={anchors_i} petal={petal_i} line={result[3]}"
            )
    print(f"final_best_line={best[0]}")


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise argparse.ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("p", type=_plain_int)
    parser.add_argument("n", type=_plain_int)
    parser.add_argument("generator", type=_plain_int)
    parser.add_argument("--trials", type=_plain_int, default=10)
    parser.add_argument("--seed", type=_plain_int, default=399)
    args = parser.parse_args()
    try:
        run(args.p, args.n, args.generator, args.trials, args.seed)
    except ValueError as error:
        parser.error(str(error))
