#!/usr/bin/env python3
"""Exact diagonal-projectivity fibers for complementary pair locators."""

import argparse
import itertools
import random
from collections import Counter


def projective(v, p):
    for x in v:
        if x % p:
            z = pow(x % p, p - 2, p)
            return tuple(y * z % p for y in v)
    raise ValueError("zero projective vector")


def pair_value(x, y, anchors, p):
    return tuple((a - x) * (a - y) % p for a in anchors)


def max_fiber(left, right, anchors, p):
    lp = [(e, pair_value(*e, anchors, p)) for e in itertools.combinations(left, 2)]
    rp = [(e, pair_value(*e, anchors, p)) for e in itertools.combinations(right, 2)]
    counts = Counter()
    witnesses = {}
    for le, u in lp:
        for re, v in rp:
            # Diagonal d sends u projectively to v. Anchors are disjoint from petals,
            # so all coordinates are nonzero; normalize d0=1.
            d = projective(tuple(v[i] * pow(u[i], p - 2, p) % p for i in range(3)), p)
            counts[d] += 1
            witnesses.setdefault(d, []).append((le, re))
    d, count = counts.most_common(1)[0]
    return count, d, witnesses[d]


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


def run(p, n, generator, trials, seed):
    # The fibers are over the order-n subgroup mu_n of F_p with k = n/4.
    # Without these checks (p - 1) // n truncates or zeta has a smaller
    # order, so anchors/petals are drawn from a repeated-point multiset
    # while the output still claims the requested n and k; trials < 1
    # left `best` as None and crashed after doing no work.
    if not _is_prime(p):
        raise ValueError("p must be prime")
    if n < 12 or n % 4:
        raise ValueError("n must be a multiple of 4 at least 12 "
                         "(3 anchors plus two disjoint k+1 petals, k = n/4)")
    if (p - 1) % n:
        raise ValueError("n must divide p - 1")
    if not 1 <= generator < p:
        raise ValueError("generator must lie in 1..p-1")
    if trials < 1:
        raise ValueError("trials must be at least 1")
    zeta = pow(generator, (p - 1) // n, p)
    # Exact order n: zeta^(n/q) != 1 for every prime divisor q of n.
    rest, q = n, 2
    while q * q <= rest:
        if rest % q == 0:
            if pow(zeta, n // q, p) == 1:
                raise ValueError(
                    "generator does not yield a primitive n-th root of unity")
            while rest % q == 0:
                rest //= q
        q += 1
    if rest > 1 and pow(zeta, n // rest, p) == 1:
        raise ValueError("generator does not yield a primitive n-th root of unity")
    domain = [pow(zeta, i, p) for i in range(n)]
    rng = random.Random(seed)
    k = n // 4
    best = None
    for trial in range(trials):
        indices = list(range(n))
        rng.shuffle(indices)
        anchors_i = indices[:3]
        left_i = indices[3 : 3 + k + 1]
        right_i = indices[3 + k + 1 : 3 + 2 * (k + 1)]
        if len(right_i) < k + 1:
            raise ValueError("domain too short for disjoint test sets")
        result = max_fiber(
            [domain[i] for i in left_i], [domain[i] for i in right_i],
            [domain[i] for i in anchors_i], p)
        record = (result[0], anchors_i, left_i, right_i, result[1], result[2])
        if best is None or record[0] > best[0]:
            best = record
            print(
                f"trial={trial} best={best[0]} n={n} k={k} target4k={4*k} "
                f"anchors={anchors_i} left={left_i} right={right_i} d={best[4]}"
            )
    print(f"final_best={best[0]} witness={best[5]}")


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
    parser.add_argument("--trials", type=_plain_int, default=1000)
    parser.add_argument("--seed", type=_plain_int, default=397)
    args = parser.parse_args()
    try:
        run(args.p, args.n, args.generator, args.trials, args.seed)
    except ValueError as error:
        parser.error(str(error))
