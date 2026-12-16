#!/usr/bin/env python3
"""Pair deletion for affine messages on 16 and 32 sites.

This independently computes the upper recurrence by maximizing the admissible
population, then tests the lower constructions on actual smooth domains.
See docs/research/proximity-gap/affine-pair-deletion.md.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, isqrt
from random import Random

P = 65537
MAXIMA = {
    16: (*range(1, 8), 16, 18, 20, 33),
    32: (*range(1, 16), 32, 34, 36, 38, 40, 53, 66, 69, 96, 107),
}
NEXT_LOWER = {16: 48, 32: 136}


def first_failure(n, budget):
    """First failing error count at the prize tolerance, or None beyond this table."""
    if n not in MAXIMA or type(budget) is not int or budget < 0:
        raise ValueError("Use length 16 or 32 and a nonnegative integer budget.")
    return next((e for e, count in enumerate((*MAXIMA[n], NEXT_LOWER[n]))
                 if budget < count), None)


@cache
def upper(n, t, cap):
    """Maximize over all possible removed core sizes and pair populations."""
    if t > n:
        return 0
    if t < 2:
        return float("inf")
    return max(
        (min(r * comb(n, 2) // comb(t, 2), r + upper(n - d, t - 1, r))
         for r in range(1, cap + 1) for d in range(2, n + 1) if r * (t - d) <= n - d),
        default=0,
    )


def bad(sites, u, v, t, prime=P):
    """All finite bad labels by interpolation on two positions."""
    result = set()
    for i, j in combinations(range(len(sites)), 2):
        inverse = pow(sites[i] - sites[j], -1, prime)
        count = Counter()
        core = 0
        for h, x in enumerate(sites):
            a = (x - sites[j]) * inverse % prime
            du = (u[h] - a * u[i] - (1 - a) * u[j]) % prime
            dv = (v[h] - a * v[i] - (1 - a) * v[j]) % prime
            if dv:
                count[-du * pow(dv, -1, prime) % prime] += 1
            elif du == 0:
                core += 1
        # The extra position giving a counted ratio proves nonjointness.
        result.update(z for z, r in count.items() if core + r >= t)
    return result


def ordinary(sites, t):
    """One disjoint block of t-1 sites per affine pair, plus free values."""
    n = len(sites)
    heads = n // (t - 1)
    size = heads * (n - t + 1)
    assert t >= 3 and P > max(size, comb(size, 2))
    rng = Random(160032 * n + t)
    for _ in range(100):
        def row():
            coeff = [(rng.randrange(P), rng.randrange(P)) for _ in range(heads)]
            words = [[(a + b * x) % P for x in sites] for a, b in coeff]
            received = [words[j][i] if j < heads else rng.randrange(P)
                        for i in range(n) for j in [i // (t - 1)]]
            return received, words

        u, left = row()
        v, right = row()
        labels = set()
        for j in range(heads):
            for i in range(n):
                if i // (t - 1) == j or v[i] == right[j][i]:
                    continue
                labels.add((left[j][i] - u[i]) * pow(v[i] - right[j][i], -1, P) % P)
        if len(labels) == size:
            return labels, bad(sites, u, v, t)
    raise ArithmeticError("No distinct direction sample")


def rotation(sites):
    """A 3a-1 cycle with a pairs of consecutive sites and a-1 spare sites."""
    n = len(sites)
    a = (n + 1) // 3
    assert 3 * a - 1 == n and a >= 8
    b = sites[1]
    inv = pow(b, -1, P)
    rho = next(x for x in range(1, P) if pow(x, n, P) != 1)
    c = (1 - rho) * pow(inv - rho, -1, P) % P
    assert c not in (0, 1) and (1 - c * inv - rho * (1 - c)) % P == 0
    u, v = [], []
    labels = set()
    for j, x in enumerate(sites):
        if j % 3 == 0:
            u.append(x)
            v.append(1)
            labels.update((-x % P, -rho * x % P))
        elif j % 3 == 1:
            u.append(c * inv * x % P)
            v.append(c)
            labels.add(-rho * x % P)
        else:
            u.append(0)
            v.append(0)
            labels.update((-x % P, -x * inv % P))
    assert len(labels) == 5 * a - 2
    return labels, bad(sites, u, v, a + 1)


def run():
    assert all(P % x for x in range(2, isqrt(P) + 1))
    assert pow(3, (P - 1) // 2, P) == P - 1
    if __package__:
        from .probe_affine_core_prices import aligned, verify_upper
    else:
        from probe_affine_core_prices import aligned, verify_upper
    verify_upper()
    for n, first, terminal in [(16, 6, 48), (32, 8, 136)]:
        z = pow(3, (P - 1) // n, P)
        sites = [pow(z, i, P) for i in range(n)]
        assert len(set(sites)) == n and pow(z, n, P) == 1
        counts = []
        for t in range(n, first - 1, -1):
            if (n, t) == (32, 12):
                # This row uses the sharper three-pair argument in the note.
                claimed = 53
                labels, found = rotation(sites)
            elif (n, t) == (32, 8):
                claimed = 107
                labels, u, v = aligned(sites, t, P)
                found = bad(sites, u, v, t)
            else:
                claimed = n // (t - 1) * (n - t + 1)
                assert upper(n, t, n - t + 1) == claimed
                labels, found = ordinary(sites, t)
            assert found == labels and len(found) == claimed
            counts.append(claimed)
        if n == 32:
            labels, u, v = aligned(sites, 7, P)
            found = bad(sites, u, v, 7)
        else:
            labels, found = ordinary(sites, first - 1)
        assert labels <= found and len(labels) == terminal
        assert counts == sorted(counts)
        assert tuple(counts) == MAXIMA[n] and terminal == NEXT_LOWER[n]
        print(n, "sites, maxima in increasing error order", counts)
        print("At least", terminal, "at", n - first + 1, "errors")
        for budget in range(terminal):
            e = next(i for i, population in enumerate([*counts, terminal]) if population > budget)
            assert e == first_failure(n, budget)
            assert all(population <= budget for population in counts[:e])
        assert first_failure(n, terminal) is None
    print("All pair bounds, rotation labels and nonjoint hits passed.")


def _plain_int(value):
    if not (value.isascii() and value.isdigit()):
        raise ValueError("integer options read plain decimal digits only")
    return int(value)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--budget", type=_plain_int, help="look up the first failure at 128-bit tolerance")
    args = parser.parse_args()
    if args.budget is not None:
        if args.budget < 0:
            parser.error("the budget must be nonnegative")
        for length in MAXIMA:
            first = first_failure(length, args.budget)
            if first is not None:
                print(length, "sites, first failure at", first, "errors")
            else:
                print(length, "sites, beyond the verified budget range of this table")
        raise SystemExit(0)
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    run()
