#!/usr/bin/env python3
"""Census lines through quadratic coefficient points of dyadic-domain pairs."""

import argparse
import itertools
from collections import defaultdict


def inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def normalize_line(a: int, b: int, c: int, p: int):
    values = (a % p, b % p, c % p)
    for value in values:
        if value:
            scale = inv(value, p)
            return tuple(x * scale % p for x in values)
    raise ValueError("zero line")


def _is_prime(p: int) -> bool:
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


def run(p: int, n: int, generator: int) -> None:
    # The census is over the dyadic domain mu_n in F_p: without these checks
    # (p - 1) // n truncates or zeta has a smaller order, the domain repeats
    # points, and the histogram describes that repeated multiset while still
    # being labelled with the requested n.
    if not _is_prime(p):
        raise ValueError("p must be prime")
    if n < 2 or n & (n - 1):
        raise ValueError("n must be a power of two at least 2")
    if (p - 1) % n:
        raise ValueError("n must divide p - 1")
    if not 1 <= generator < p:
        raise ValueError("generator must lie in 1..p-1")
    zeta = pow(generator, (p - 1) // n, p)
    if pow(zeta, n // 2, p) == 1:
        raise ValueError("generator does not yield a primitive n-th root of unity")
    domain = [pow(zeta, i, p) for i in range(n)]
    pairs = list(itertools.combinations(range(n), 2))
    points = [(1, -(domain[i] + domain[j]) % p, domain[i] * domain[j] % p)
              for i, j in pairs]
    lines = defaultdict(set)
    for a in range(len(pairs)):
        x = points[a]
        for b in range(a + 1, len(pairs)):
            y = points[b]
            line = normalize_line(
                x[1] * y[2] - x[2] * y[1],
                x[2] * y[0] - x[0] * y[2],
                x[0] * y[1] - x[1] * y[0], p)
            lines[line].update((a, b))
    histogram = defaultdict(int)
    max_nonstar = 0
    witness = None
    for ids in lines.values():
        histogram[len(ids)] += 1
        common = set(pairs[next(iter(ids))])
        for idx in ids:
            common &= set(pairs[idx])
        if not common and len(ids) > max_nonstar:
            max_nonstar = len(ids)
            witness = [pairs[idx] for idx in sorted(ids)]
    print(f"p={p} n={n} zeta={zeta} histogram={dict(sorted(histogram.items()))}")
    print(f"max_nonstar={max_nonstar} witness={witness}")


def _plain_int(value: str) -> int:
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
    args = parser.parse_args()
    try:
        run(args.p, args.n, args.generator)
    except ValueError as error:
        parser.error(str(error))
