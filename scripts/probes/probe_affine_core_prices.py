#!/usr/bin/env python3
"""Exact residual pair bounds for dimension two. See affine-core-prices.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import comb, lcm

# All denominators are positive integers at most the domain size.
UNIT = lcm(*range(1, 33))


def pairs(n):
    return comb(n, 2)


@cache
def min_charge(rates, hits, largest):
    """Lower bound on one label's pair charge, multiplied by UNIT."""
    n = len(rates) - 1
    assert 2 <= hits <= n and 2 <= largest <= n
    assert list(rates) == sorted(rates) and all(UNIT % r == 0 for r in rates[2:])
    price = (0, 0, *(UNIT // r for r in rates[2:]))
    candidates = []
    for x in range(hits, n + 1):
        for d in range(2, min(largest, x) + 1):
            # The largest line on these x points uses d sites. Each other
            # line of size j uses at least j-1 sites off that line. Those
            # outside pairs cannot be reused on any third line.
            q = min(d, x - d + 1)
            other = pairs(x) - pairs(d)
            savings = max([0] + [
                pairs(x - d) * pairs(j) * (price[2] - price[j]) // pairs(j - 1)
                for j in range(3, q + 1)])
            tail = max(other * price[q], other * price[2] - savings)
            candidates.append(pairs(d) * price[d] + tail)
    return min(candidates)


def line_caps(n, t, removed, sevens):
    """All allowed intersection patterns with the previously deleted blocks."""
    left, hits = n - sum(removed), t - len(removed)
    sizes = [0, 0]
    for d in range(2, left + 1):
        best = 0
        for mask in range(1 << len(removed)):
            # Before removal i, this same line also contained its marked
            # sites in block i and every later block.
            if any(d + (mask >> i).bit_count() > h for i, h in enumerate(removed)):
                continue
            if sevens and any(h == 7 and (mask >> i & 1) for i, h in enumerate(removed)):
                continue
            lost = sum(h for i, h in enumerate(removed) if mask >> i & 1)
            fresh = max(1, t - d - mask.bit_count())
            r = (n - d - lost) // fresh
            if d < hits:
                r = min(r, (left - d) // (hits - d))
            best = max(best, r)
        # A monotone majorant simplifies the price calculation.
        sizes.append(max(best, sizes[-1]))
    assert sizes[2] > 0
    return tuple(sizes)


@cache
def branches(n, t, removed=(), sevens=False):
    """One upper bound per possible largest line size, after the specified removals."""
    left, hits = n - sum(removed), t - len(removed)
    if left < hits:
        return {0: 0}
    if hits < 2:
        return {0: comb(n, 3)}  # A detecting triple for each original label.
    rates = line_caps(n, t, removed, sevens)
    out = {}
    for d in range(2, min(left, removed[-1] if removed else n) + 1):
        price_bound = UNIT * pairs(left) // min_charge(rates, hits, d)
        tail = max(branches(n, t, removed + (d,), sevens).values())
        out[d] = min(price_bound, rates[d] + tail)
    return out


def small_lines():
    # Four disjoint five-site lines could be removed successively.
    assert max(branches(32, 8, (5,) * 4).values()) == 63
    assert 4 * 9 + 63 < 108
    # Prices are 7 per pair on a 2- or 3-line, 5 per pair on a 4- or 5-line.
    # On eight points there are at most two four-site lines. A five-site
    # line permits only one further four-site line. The two lines cover
    # all eight points and all other lines have at most two of them.
    assert 3 * 4 - pairs(3) > 8 and 5 + 4 - 1 == 8
    assert pairs(8) * 7 - 2 * (pairs(5) + pairs(4)) == 164
    assert min(5 * pairs(9), 5 * pairs(10)) >= 164
    assert 2 * pairs(5) * 5 + (pairs(9) - 2 * pairs(5)) * 7 == 212
    # At r=8 the residual 3 sites beyond the minimum allow at most
    # three different intersecting high lines. An incident edge needs
    # a witness through both lines. Three such lines use >=12 sites.
    assert 27 - 8 * 3 == 3 and 3 * 5 - pairs(3) > 32 - 7 * 3
    # For x saturated and y eight-label lines, count edges conservatively.
    num = 0
    for x in range(4):
        for y in range(13 - x):
            edges = max(0, x + y - 3)
            assert 108 * 164 + (212 - 164) * edges > 35 * pairs(32) + 100 * x + 50 * y
            num += 1
    print("Maximum line size at most five excluded for", num, "high-line populations")


def verify_upper():
    base = branches(32, 8)
    assert [base[d] for d in range(2, 8)] == [88, 88, 108, 109, 101, 108]
    assert max(base[d] for d in range(8, 33)) <= 102
    # Every seven-site line may be chosen first. Under 108 labels it
    # must have all 25 extensions. Recompute with the implied disjointness.
    assert max(branches(32, 8, (7,)).values()) == 83
    assert branches(32, 8, (), True)[7] == 107
    small_lines()
    print("Initial bounds by maximum line size 2 through 7", [base[d] for d in range(2, 8)])
    print("At least 8 sites on one line", max(base[d] for d in range(8, 33)))
    print("Seven-site case after saturation", branches(32, 8, (), True)[7])
    assert max(branches(16, 5).values()) == 80
    print("16 sites at five agreements, upper bound 80")


def aligned(sites, t, p):
    """Construct 107 or 136 distinct bad labels by aligning one additional family."""
    assert len(sites) == 32 and t in (7, 8)
    starts = [0, 4, 9, 13, 18, 22, 27] if t == 8 else [0, 5, 10, 16, 21, 26]
    h = 4 if t == 8 else 5
    group = set(sites)
    assert len(group) == 32 and all(sites[j] == pow(sites[1], j, p) for j in range(32))
    assert pow(sites[1], 32, p) == 1
    blocks = [{sites[i + j] for i in starts} for j in range(h)]
    free = group - set.union(*blocks)
    assert len(free) == t - h
    inv = [pow(sites[j], -1, p) for j in range(h)]
    coef, ratios = [], {}
    for j in range(h):
        for c in range(1, p):
            if c in coef:
                continue
            new = {(i, j): (coef[i] * inv[i] - c * inv[j]) * pow(coef[i] - c, -1, p) % p
                   for i in range(j)}
            induced = [pow(x, 32, p) for x in (*ratios.values(), *new.values())]
            if len(set(induced) | {0, 1}) == len(induced) + 2:
                coef.append(c)
                ratios.update(new)
                break
        else:
            raise ArithmeticError("No coefficient separates the requested direction cosets")
    cross = {-x * ratios[i, j] % p for i, j in combinations(range(h), 2)
             for x in blocks[i] | blocks[j]}
    unused = {-x * a % p for x in free for a in inv}
    common = {-sites[i] % p for i in starts}
    labels = cross | unused | common
    assert len(cross) == pairs(h) * 2 * (t - 1)
    assert len(unused) == h * len(free)
    assert len(labels) == h * (33 - t) + t - 1
    received = {x: (0, 0) for x in free}
    for j, block in enumerate(blocks):
        received.update({x: (coef[j] * inv[j] * x % p, coef[j]) for x in block})
    u, v = zip(*(received[x] for x in sites), strict=True)
    return labels, u, v


def main():
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    verify_upper()
    if __package__:
        from .probe_affine_pair_deletion import P, bad
        from .probe_list_quotients_transfer import P1, P2, certify
    else:
        from probe_affine_pair_deletion import P, bad
        from probe_list_quotients_transfer import P1, P2, certify
    for p in (P, P1, P2):
        g = 3 if p == P else certify(p)
        sites = [pow(g, i * ((p - 1) // 32), p) for i in range(32)]
        # Translate the subgroup. The scalar ratios do not require a
        # chosen ordering of the received columns.
        for t, goal in ((8, 107), (7, 136)):
            labels, u, v = aligned(sites, t, p)
            found = bad(sites, u, v, t, p)
            assert len(labels) == goal and labels <= found
            if t == 8:
                assert found == labels
            moved = bad([5 * x % p for x in reversed(sites)], u[::-1], v[::-1], t, p)
            assert moved == found
            print(p, t, "agreements, aligned labels", len(labels), "direct count", len(found))


if __name__ == "__main__":
    main()
