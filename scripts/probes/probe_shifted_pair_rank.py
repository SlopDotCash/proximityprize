#!/usr/bin/env python3
"""Check the shifted-pair MCA bound in docs/research/proximity-gap/shifted-pair-rank.md.

The space comes from Frigo and shelat, https://opencryptology.org/2026/2481.pdf,
section 3. The scalar witness test and rank comparison below are independent.
Requires Python 3.9+ and no external libraries.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product

P1 = 2**30 * (2**128 + 192) + 1
P2 = 2**30 * (2**129 + 13) + 1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def extra_rank(p, xs, k, s, u, v):
    """Row reduction of RS_(k+s) and the shifts of both received words."""
    rows = [tuple(pow(x, a, p) for x in xs) for a in range(k + s)]
    for word in (u, v):
        for a in range(s + 1):
            rows.append(tuple(w * y % p for w, y in zip(word, rows[a])))
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = tuple(t * inv % p for t in row)
                break
            row = tuple((a - x * b) % p for a, b in zip(row, pivots[i]))
    return len(pivots) - k - s


def interpolate_profile(p, xs, k, u, v):
    """All bad labels and witness error weights, without iterating over F_p.

    Interpolate both words separately on each k-set. A further hit with
    nonzero slope forces a single bad label. A common zero hits for all labels.
    """
    profile = defaultdict(set)
    n = len(xs)
    for basis in combinations(range(n), k):
        a, b = list(u), list(v)
        weight = [1] * n
        for i in basis:
            inv = pow(weight[i], -1, p)
            c, d = a[i] * inv % p, b[i] * inv % p
            for j, x in enumerate(xs):
                a[j] = (a[j] - c * weight[j]) % p
                b[j] = (b[j] - d * weight[j]) % p
                weight[j] = weight[j] * (x - xs[i]) % p
        common = sum(r == t == 0 for r, t in zip(a, b))
        hits = Counter(-r * pow(t, -1, p) % p for r, t in zip(a, b) if t)
        for z, count in hits.items():
            profile[z].add(n - common - count)
    return dict(profile)


def brute_profile(p, u, v, code):
    """Directly test the full agreement set of every challenge and codeword."""
    profile = defaultdict(set)
    for z in range(p):
        w = tuple((a + z * b) % p for a, b in zip(u, v))
        for f in code:
            sites = [i for i, y in enumerate(w) if y == f[i]]
            if not any(all(g[i] == v[i] for i in sites) for g in code):
                profile[z].add(len(u) - len(sites))
    return dict(profile)


def normalized_words(p, n, k):
    # Subtract the unique codeword on the first k sites. Independent nonzero
    # scalings only permute scalar labels and preserve every rank and weight.
    for tail in product(range(p), repeat=n - k):
        if next((x for x in tail if x), 1) == 1:
            yield (0,) * k + tail


def audit(p, xs, k, u, v, profile, s):
    n = len(xs)
    d = extra_rank(p, xs, k, s, u, v)
    context = p, xs, k, s, u, v, d
    for weights in profile.values():
        for t in weights:
            if n - t >= k + s + 1:
                check(d >= 1 + min(s + 1, t), (context, t))
    if d > s + 1 or k + s + d >= n:
        return d, 0, 0
    tight = 0
    for e in range(n - k - s):
        bad = sum(min(weights) <= e for weights in profile.values())
        cap = d // max(1, d - e)
        check(bad <= cap, (context, e, bad, cap))
        tight += int(bad == cap and cap > 0)
    return d, n - k - s, tight


def exhaustive(p, n, k):
    xs = tuple(range(n))
    code = [tuple(sum(c * pow(x, a, p) for a, c in enumerate(coefs)) % p
                  for x in xs) for coefs in product(range(p), repeat=k)]
    words = list(normalized_words(p, n, k))
    checked = tight = 0
    for u, v in product(words, repeat=2):
        direct = brute_profile(p, u, v, code)
        obtained = interpolate_profile(p, xs, k, u, v)
        check(direct == obtained, (p, n, k, u, v, direct, obtained))
        for s in range(n - k):
            _, tests, equalities = audit(p, xs, k, u, v, direct, s)
            checked += tests
            tight += equalities
    print(f"F_{p} n={n} k={k}  pair classes={len(words)**2}"
          f"  applicable rank/radius tests={checked}  positive equalities={tight}")


def smooth_grid(p):
    for seed in range(2, p):
        w = pow(seed, (p - 1) // 16, p)
        if pow(w, 8, p) == p - 1:
            return tuple(pow(w, i, p) for i in range(16))
    raise ValueError(p)


def compare(p):
    xs = smooth_grid(p)
    k, s = 4, 3
    # Each row contains the two words, error allowance, expected d and count.
    rows = [
        ((0,) * 16, tuple(pow(x, k, p) for x in xs), 0, 1, 1),
        ((0, 1, 2, 3) + (0,) * 12, (1,) * 4 + (0,) * 12, 3, 4, 4),
        ((0, 0, 1, 1) + (0,) * 12, (1,) * 4 + (0,) * 12, 2, 4, 2),
        (tuple(-x % p for x in xs[:6]) + (0,) * 10, (1,) * 6 + (0,) * 10, 5, 5, 6),
    ]
    for u, v, e, expected_d, expected_bad in rows:
        profile = interpolate_profile(p, xs, k, u, v)
        d, _, _ = audit(p, xs, k, u, v, profile, s)
        bad = sum(min(weights) <= e for weights in profile.values())
        check((d, bad) == (expected_d, expected_bad), (p, d, bad, e))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    for parameters in ((3, 3, 1), (5, 5, 1), (5, 5, 2)):
        exhaustive(*parameters)
    fields = (17, 97, 257, 1009, 65537, 2013265921, P1, P2, BLS)
    for prime in fields:
        compare(prime)
    print(f"PASS  mu_16, k=4, s=3 over {len(fields)} primes"
          "  (d,e,bad) = (1,0,1), (4,3,4), (4,2,2), (5,5,6)")
