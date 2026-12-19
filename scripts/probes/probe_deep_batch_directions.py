#!/usr/bin/env python3
"""Exact one-fold bounds for scalar, independent and affine challenge experiments.

Run from the repository root. The proofs and the hypotheses for adaptive
replies are in docs/research/proximity-gap/deep-batch-directions.md.
"""

import argparse
from fractions import Fraction as Q
from math import ceil, comb, prod

from replay_flag_lower_rates import allowance, slice_sum, triples
from replay_pinned_list_floors import N, P_BLS, ROWS, price

TARGET = Q(1, 2**128)


def fits(limit, base, cap, pair, triple):
    """Test base + min(cap, 1 + sqrt(pair)) * cbrt(triple) <= limit."""
    if limit <= base:
        return False
    residue = (limit - base) ** 3 / triple
    if cap**3 <= residue:
        return True
    # Keep the sign check before squaring the residual term.
    d = residue - 1 - 3 * pair
    return d >= 0 and d**2 >= pair * (3 + pair) ** 2


def bits(test):
    """Largest whole security exponent in the tested upper bound."""
    lo, hi = 0, 256
    assert test(Q(1)) and not test(Q(1, 2**hi))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if test(Q(1, 2**mid)):
            lo = mid
        else:
            hi = mid
    return lo


def scalar_bounds(q, e, cap, x):
    """All input counts and widths via the two-projection inequality."""
    projection = Q(q - 1, q) ** 2
    base = Q(e + 1, q)

    def passes(a, b, risk, target=TARGET):
        # risk=1 evaluates the average guarantee. Smaller risks use Markov
        # per batch. With no first batch the cap alone applies.
        return fits(target * projection, base, cap, cap**2 * x**a / risk, x**b / risk)

    def choices(risk):
        return [
            (a, total - a)
            for total in range(1, 5)
            for a in range(total)
            if passes(a, total - a, risk)
        ]

    avg = choices(Q(1))
    tail = choices(TARGET)
    assert [s for s in avg if sum(s) <= 3] == [(1, 2)]
    assert (0, 4) in tail and all(sum(s) == 4 for s in tail)
    # One sampling batch plus one final challenge, each at half the budget.
    assert passes(0, 4, TARGET / 2, TARGET / 2)
    return (
        bits(lambda p: passes(1, 2, Q(1), p)),
        bits(lambda p: passes(0, 4, TARGET, p)),
        tail,
    )


def affine_bound(q, k, e, cap):
    """Two inputs of dimension k, output dimension k+1, exactly e errors."""
    x, y = Q(k, q), Q(k + 1, q)
    # A collision of distinct candidate pairs annihilates one nonzero
    # polynomial of degree <= k at each of three independent samples.
    collision = comb(cap, 2) * x**3
    assert collision < Q(1, q)
    # The coarse unfiltered mixing charge alone would miss the target.
    assert Q(cap, q) > TARGET
    base = Q(e + 1, q) + Q(1, q) + collision
    return bits(lambda p: fits(p, base, cap, cap**2 * x, y**2))


# Rank, number of source jet monomials and sum of their total degrees.
# Use --recount to recompute every entry of this cache from the defining sums.
DOUBLED = {
    2: (214654572982, 1181862760, 625387483695),
    4: (329328060015, 2996374617, 1965518113043),
    8: (387482838600, 5644100575, 4517040964660),
    16: (447688758240, 10270066788, 10036220031855),
}


def enlarged(row, recount):
    """Replay the pinned third-order criterion for dimension k+1."""
    k = row["k"]
    m, w, v = (2 * row[name] for name in ("m", "W", "V"))
    c = w // 3
    assert 0 < w <= v and c > 0
    rank, z, t = DOUBLED[row["den"]]
    if recount:
        rank_sum = count = degrees = 0
        for i, j, a in triples(w):
            low = i + j + a
            length = v + 1 - low
            rank_sum += slice_sum(m, length, allowance(w, i, j, a))
            count += length
            degrees += (v + low) * length // 2
        assert (rank_sum, count, degrees) == (rank, z, t)
    hits = (N * rank + k * t) // (m * z) + 1
    assert k + 1 <= hits < row["A"] and k * v < m * (hits - 1)
    assert m * (hits - 1) * z - k * t <= N * rank < m * hits * z - k * t
    r = 2 * c * v
    s = 2 * r**2
    guard = 2 * s**2
    assert max(k, r, s, guard) < P_BLS
    cost = price(k + 1, hits, v, c, 3, True)
    unit = Q(2 * (k + 1) * N, hits)
    assert cost == (
        v * (unit * (v - 1)) ** 3
        + r * (unit * (r - 1)) ** 2
        + s * unit * (s - 1)
        + guard
    )
    cap = ceil(cost)
    assert P_BLS // 2**128 < cap < 2**131
    return N - hits, cap


def check_profiles(recount):
    q = P_BLS
    assert [r["den"] for r in ROWS] == [2, 4, 8, 16]
    print("rate | errors | 1+2 avg U/M | 0+4 tail U/M | affine at e-1")
    expanded = []
    for row in ROWS:
        k, cap, e = row["k"], row["budget"], N - row["A"]
        assert k * row["den"] == N == 2**30 and N < q
        assert 0 < cap <= q // 2**128 and 2 <= e == row["floor"] - 1
        mu = k.bit_length() - 1
        assert 2**mu == k and N - e + 1 >= k + 1
        uni = scalar_bounds(q, e, cap, Q(k - 1, q))
        mle = scalar_bounds(q, e, cap, Q(mu, q))
        assert uni[2] == [(0, 4)] and mle[2] == [(0, 4), (1, 3)]
        anchor_cap = N * cap // (N - e + 1)
        aff = affine_bound(q, k, e - 1, anchor_cap)
        assert min(uni[0], aff) >= 136 and mle[0] >= 164
        assert (N - k + 4 + 2) // 3 <= e
        assert (N - k + 4) // 3 >= 4 and k - 4 >= 3
        print(f"1/{row['den']} | {e:,} | {uni[0]}/{mle[0]} | "
              f"{uni[1]}/{mle[1]} | {aff}")
        e2, cap2 = enlarged(row, recount)
        full = affine_bound(q, k, e2, cap2)
        assert full >= 132
        expanded.append((row["den"], e2, e2 - e, full, cap2))
    print("rate | expanded errors | extra errors | affine 1+2 bits | list cap")
    for den, e, gain, b, cap in expanded:
        print(f"1/{den} | {e:,} | {gain:,} | {b} | {cap}")
    print("Passing splits through four samples with each risk at 2^-128:")
    print("univariate 0+4, multilinear 0+4 and 1+3")


def reuse_example(q, grid, samples):
    """Build three genuine bad supports for samples known before the words."""
    k = 16
    roots = set(grid).intersection(samples)
    for x in grid:
        if len(roots) == k - 1 - len(samples):
            break
        roots.add(x)
    assert len(roots) == k - 1 - len(samples)

    def f(x):
        return prod(x - z for z in (*roots, *samples)) % q

    assert all(f(z) == 0 for z in samples)
    assert all((f(x) == 0) == (x in roots) for x in grid)
    groups = [set() for _ in range(3)]
    for i, x in enumerate(sorted(set(grid) - roots)):
        groups[i % 3].add(x)
    # On class i, omit the i-th point of (0,0), (1,0), (2,f).
    coeff = [(-1, 1), (0, pow(2, -1, q)), (0, 0)]
    words = {x: (0, 0) for x in roots}
    for group, (a, b) in zip(groups, coeff):
        words.update({x: (a * f(x) % q, b * f(x) % q) for x in group})
    for i in range(3):
        support = {
            x for x, (u, v) in words.items()
            if (u + i * v - (f(x) if i == 2 else 0)) % q == 0
        }
        assert support == set(grid) - groups[i]
        left, right = (j for j in range(3) if j != i)
        # At k sites the word pair uniquely forces the class-left polynomials.
        assert len(roots | groups[left]) >= k
        a, b = coeff[left]
        for x in support:
            predicted = (a * f(x) % q, b * f(x) % q)
            assert (words[x] == predicted) == (x not in groups[right])


def check_reuse():
    primes = [97, 193, 257, 65537, 998244353, 2013265921, 18446744069414584321, P_BLS]
    for q in primes:
        g = next(h for i in range(2, 1000)
                 if pow(h := pow(i, (q - 1) // 32, q), 16, q) == q - 1)
        grid = [pow(g, i, q) for i in range(32)]
        assert len(set(grid)) == 32 and pow(g, 32, q) == 1
        for samples in [(0, 0, 0), tuple(grid[:3]), (grid[0], grid[0], 0)]:
            reuse_example(q, grid, samples)
    print("Reuse obstruction checked on 8 primes and 3 sample patterns each.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recount", action="store_true", help="recompute doubled jet sums")
    check_profiles(parser.parse_args().recount)
    check_reuse()
