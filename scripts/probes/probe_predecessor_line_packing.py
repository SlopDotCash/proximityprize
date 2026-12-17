"""Check the half-rate incidence bounds and two nonsmooth cubic controls."""

import argparse
from collections import Counter
from itertools import combinations
from math import isqrt

E = 2**28 - 1
L = E // 3


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def deficit(e, m, floor, d, r):
    return d * e + (m - d) * (r - 3) - (e + r) * floor


def production():
    e = E
    check(e == 3 * L and e % 2 == 1, "parameters")
    # On each interval use a constant upper bound for d in d*e, and
    # replace m-d by m. The resulting envelope is affine in r.
    intervals = [(4, 12, 1 + e // 4), (13, L, (e + L) // 13)]
    for lo, hi, cap in intervals:
        for r in (lo, hi):
            check(cap * e + (e + 3) * (r - 3) < (e + r) * (L - 1), ("large", r))
    check((L - 1) * (e + 3) > (L - 1) * e, "size at slack three")
    check(e + (2 * L + 3) * L < e * (L - 1), "dense pair")
    for r in (3, 2 * L):
        check(3 * e + (2 * L + 3) * (r - 3) < (e + r) * (L - 1), ("remainder", r))
    for m, floor, d, first in [
        (e + 2, L - 1, 2, 134217727),
        (e + 2, L - 1, 3, 134217726),
        (e + 3, L, 2, 134217729),
        (e + 3, L, 3, 134217728),
    ]:
        check(m - d > floor, "monotone deficit")
        check(
            deficit(e, m, floor, d, first - 1) < 0 <= deficit(e, m, floor, d, first),
            "cutoff",
        )
    check(2 * 134217728 > e, "impossible saturated triple")
    check(
        [deficit(e, e + 2, L - 1, 3, r) for r in (134217726, 134217727)]
        == [3, 178956973],
        "triple slack",
    )
    check(2 * 2**20 < L, "subgroup collision cap")
    print("minimum covers", (e + 4) // 3, (e + 4) // 2)


def control(p, e, core):
    """Enumerate all locator supports and all anchor pairs in both populations."""
    ell = e // 3
    labels = sorted({pow(x, 3, p) for x in core})
    check(len(labels) == e + 3 and len(core) == 3 * len(labels), "core size")
    supports = {}
    for t in labels:
        # f_t = (X^(e+3) - t^(ell+1)) / (X^3-t), including removable values.
        roots = set()
        for x in core:
            y = pow(x, 3, p)
            if not sum(pow(t, j, p) * pow(y, ell - j, p) for j in range(ell + 1)) % p:
                roots.add(x)
        check(len(roots) == e, "error weight")
        supports[t] = roots
    for population in (labels, labels[1:]):
        freq = Counter(x for i in population for x in supports[i])
        floor = ell - (len(population) == e + 2)
        check(
            set(freq) == core
            and min(freq.values()) == floor
            and max(freq.values()) == ell,
            "site load",
        )
        tight = set()
        for i, j in combinations(population, 2):
            U = supports[i] | supports[j]
            block = [k for k in population if supports[k] <= U]
            r = len(U) - e
            d = len(block)
            check(r >= 3 and (d - 1) * r <= e, "omission count")
            check(
                min(sum(x in supports[k] for k in block) for x in U) >= d - 1,
                "coordinate multiplicity",
            )
            check(
                all(
                    len(supports[k] & U) <= r - 3 for k in population if k not in block
                ),
                "outsider intersection",
            )
            check(deficit(e, len(population), floor, d, r) >= 0, "incidence")
            if d >= 4:
                check(r == 3 and d in (ell, ell + 1), "tight line")
                tight.add(frozenset(U))
        check(
            len(tight) == 3
            and set().union(*tight) == core
            and sum(map(len, tight)) == len(core),
            "three disjoint tight lines",
        )
        print(f"p={p} e={e} labels={len(population)} tight lines={len(tight)}")


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    # The actual F_73 support family in probe_cubic_apolar_witness.py.
    control(73, 15, {pow(5, i + 4 * j, 73) for i in range(3) for j in range(18)})
    p = 397
    check(all(p % d for d in range(2, isqrt(p) + 1)), "prime")
    control(p, 63, {x * x % p for x in range(1, p)})


if __name__ == "__main__":
    main()
