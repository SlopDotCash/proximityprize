#!/usr/bin/env python3
"""List bounds by simultaneous negative doubling and an opposite-fibre palette.

Standard library only. See docs/research/proximity-gap/list-quotients-transfer.md.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt, prod

LENGTH = 1 << 30
P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513

# Factor inputs from _PrizeShapePrimeP30{,Second}.lean and BlsScalarSubgroup.lean.
FACTORS = {
    P1: [2] * 36 + [7] * 3 + [26407, 279991, 4533259, 462478642316479903],
    462478642316479903: [2, 3, 479, 15391, 10455338053],
    10455338053: [2, 2, 3, 3, 223, 829, 1571],
    P2: [2] * 30 + [3, 5, 5, 7, 71, 202172094073993, 90308905535905320959],
    202172094073993: [2, 2, 2, 3, 7, 462983, 2599243],
    90308905535905320959: [2, 45154452767952660479],
    45154452767952660479: [2, 59494517, 379484152867],
    379484152867: [2, 3, 3, 7, 13, 31, 7473397],
    BLS: [2] * 32 + [3, 11, 19, 10177, 125527, 859267, 906349, 906349,
                      2508409, 2529403, 52437899, 254760293, 254760293],
}


@lru_cache(None)
def certify(p):
    """Lucas criterion with full factorization and trial division at the leaves."""
    if p not in FACTORS:
        assert 2 <= p < 300000000 and all(p % i for i in range(2, isqrt(p) + 1))
        return
    assert prod(FACTORS[p]) == p - 1
    for q in set(FACTORS[p]):
        certify(q)
    for a in range(2, 100):
        if pow(a, p-1, p) == 1 and all(pow(a, (p-1)//q, p) != 1 for q in set(FACTORS[p])):
            return a
    raise ArithmeticError(p)


def histogram(depth, size, u, radius=None):
    """Counts per signed sibling-difference vector, sorted also by S/2 mod 2.

    A table row is (first path sum, inverse path sum, root occupancy,
    support size, multiplicity). Equal tables represent different vectors.
    """
    initial = tuple((a, b, a+b, a+b, 1) for a, b in product(range(2), repeat=2))
    states = {(0, 0, initial): 1}
    for level in range(2, depth+1):
        items = list(states.items())
        if level == depth:
            lookup = [{(v, w, r, s): c for v, w, r, s, c in key}
                      for (_, _, key), _ in items]
        nxt = Counter()
        hist = [Counter(), Counter()]
        low = max(0, u - (depth-level))
        for index, ((cost1, parity1, left), x) in enumerate(items):
            for j in range(index+1):
                (cost2, parity2, right), y = items[j]
                cost = cost1+cost2
                if radius is not None and cost > radius:
                    continue
                mult = x*y*(2 if j < index else 1)
                bins = defaultdict(Counter)
                if level == depth:
                    for v, w, r, s, c in left:
                        for rr in range(3):
                            cc = lookup[j].get((v, w, rr, size-s-2*u+v+w), 0)
                            if cc and (radius is None or cost+abs(r-rr) <= radius):
                                bins[r-rr][()] += c*cc
                    left_rows = ()
                else:
                    left_rows = left
                for v, w, r, s, c in left_rows:
                    for vv, ww, rr, ss, cc in right:
                        if v != vv or w != ww or s+ss > size:
                            continue
                        diff = r-rr
                        if radius is not None and cost+abs(diff) > radius:
                            continue
                        for a in range(max(0, low-v), min(1, u-v)+1):
                            for b in range(max(0, low-w), min(1, u-w)+1):
                                t = s+ss+a+b
                                if t <= size:
                                    bins[diff][v+a, w+b, a+b, t] += c*cc
                for diff, bucket in bins.items():
                    parity = parity1 ^ parity2 ^ ((diff & 1) if level == 3 else 0)
                    if level == depth:
                        hist[parity][bucket[()]] += mult
                    else:
                        key = tuple(sorted((*row, n) for row, n in bucket.items()))
                        nxt[cost+abs(diff) if radius is not None else 0, parity, key] += mult
        states = nxt
    return hist


def choose(hist, budget, order):
    """Shortest prefix passing the pigeonhole test within one parity."""
    results = []
    for parity, counts in enumerate(hist):
        need = (order//4)*budget
        num = mass = 0
        for pop, freq in sorted(counts.items(), reverse=True):
            take = min(freq, (need-mass)//pop+1)
            num += take
            mass += pop*take
            if mass > need:
                results.append((num, parity, mass, (4*mass+order-1)//order, LENGTH//(order*2*num)))
                break
    return min(results, default=None)


def check_small():
    """Exhaust supports at N=16, independently computing the two labels."""
    n = 16
    sites = [i for i in range(1, n) if i != n//2]
    roots = {}
    for p in (P1, P2, BLS):
        a = certify(p)
        g = pow(a, (p-1)//LENGTH, p)
        assert pow(g, LENGTH//2, p) == p-1
        z = pow(g, LENGTH//n, p)
        roots[p] = [pow(z, i, p) for i in range(n)]
        print("prime", p, "generator", a, "budget", p//2**128)
    joint = {}
    opposite = defaultdict(set)
    populations = defaultdict(Counter)
    for t in range(len(sites)+1):
        for T in combinations(sites, t):
            s = 0
            weights = Counter()
            for leaf in range(1, n, 2):
                j = leaf
                while j:
                    weights[leaf] += int(j in T)
                    j = -2*j % n
            if len(set(weights.values())) != 1:
                continue
            u = weights[1]
            for j in range(2, n, 2):
                k = j
                while k:
                    s += j*(k in T)
                    k = -2*k % n
            s %= n
            x = Counter(min(j, n-j) for j in T)
            diff = tuple(x[j]-x[n//2-j] for j in (2, 1, 3))
            assert s % 2 == 0 and s//2 % 2 == diff[0] % 2
            populations[t, u, s//2 % 2][diff] += 1
            for p, r in roots.items():
                # Multiply modulo Y^3-1 by cyclic convolution, plus value at 0.
                rem = (1, 0, 0)
                for j in T:
                    rem = tuple((rem[i-1]-r[j]*rem[i]) % p for i in range(3))
                label = (rem, prod(-r[j] for j in T) % p)
                key = p, t, u, s
                assert joint.setdefault(key, label) == label
                opposite[key, diff].add(prod(-1-r[j] for j in T) % p)
    assert max(map(len, opposite.values())) <= 2
    for t in range(15):
        for u in range(4):
            for bit, counts in enumerate(histogram(3, t, u)):
                assert counts == Counter(populations[t, u, bit].values())
    print("N=16 all 16384 supports checked")


def mixed_limits():
    """All single-sign-per-arity mixtures, with at least two distinct arities."""
    budget = BLS//2**128
    assert max(comb(127, 63), comb(255+23, 23)) < budget
    # Quaternary forests with depths (5,5,5) or (5,5,6), z=3/5.
    f = [1]
    for _ in range(5):
        f = [5*x**4 + 3*y**4 for x, y in zip(f+[0], [0]+f)]
    g = [5*x**4 + 3*y**4 for x, y in zip(f+[0], [0]+f)]
    cap = [max(f)**2 * max(a) // (3**136 * 5**(n-1-136))
           for a, n in ((f, 1024), (g, 2048))]
    assert max(cap) < 2**109
    checked = 0
    for j in range(2, 31):
        c = 2**j
        degree = 2*c - (2 if c >= 8 else 0)
        for i in range(j, 31):
            n = 2**i
            for rate, delta in zip((2, 4, 8, 16), (3*2**22, 5*2**21, 2**23, 2**22)):
                checked += 1
                if n//c <= 128 or (degree+1)*(LENGTH//n) <= delta:
                    continue
                t = n//rate + degree
                if n//c > 256 or rate == 8:
                    assert (c, n, t) == (4, rate*128, 136) and rate in (8, 16)
                else:
                    assert rate == 16 and n//c == 256 and (t-1)//(c-1) <= 23
    print("mixed envelopes", checked, "quaternary cap", cap)


def main():
    check_small()
    mixed_limits()
    for depth, size, target, radius, old, gains in [
        (6, 68, 3, 4, 494927873, (2288, 814)),
        (7, 36, 1, 6, 918552577, (25, 8)),
        (6, 36, 2, None, 763363329, (0, None)),
    ]:
        order = 2**(depth+1)
        hist = histogram(depth, size, target, radius)
        rate = order//(size-4)
        assert order == rate*(size-4) and old == LENGTH-(size+1)*(LENGTH//order)+1
        if radius is None:
            # Independent root-omitted quarter population (two binary subtrees).
            assert sum(w*c for H in hist for w, c in H.items()) == 71522168165
        for p, gain in zip((P1, P2), gains):
            row = choose(hist, p//2**128, order)
            if gain is None:
                assert row is None
                continue
            assert row[-1] == gain
            print("rate", rate, "budget", p//2**128, "K bit mass list gain", row,
                  "ceiling" if gain else "insufficient slots", old-gain if gain else "")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
