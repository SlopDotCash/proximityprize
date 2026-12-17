#!/usr/bin/env python3
"""Exact certificate for the quarter-rate construction with two unequal sibling pairs.

The finite search selects a family. Its size and the three incidence sums
are checked independently of the heuristic used to find candidate trees.
Run with --direct to verify selected trees again by ordinary convolution.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product

from probe_quarter_block_anchor import (
    CHOICES, FIBER, MASK, SIZE, SLOTS, WIDTH, convolution_at_size, unpack,
)

MAX_TARGET = 7
RAW, OPPOSITE, QUARTER = range(3)
MODES = (RAW, OPPOSITE, QUARTER)
EXPECTED = (
    6468844850969428371671507373140470771484,
    2209685603939107405072835555092435548,
    607820674061586576463812529727709276,
)
OLD = 67623097840142525592671222114236359089843952345637056157344942301963968577536
BOUND = 68770345248463737470024803523479887446975366909187226323555075791077513363456


def marks(shape):
    """A string ltrv encodes four leaf targets (l, l+t, r, r+v)."""
    return sum(map(int, shape[1::2]))


def blocks():
    pairs = [(l, t) for l in range(1, MAX_TARGET + 1)
             for t in (0, 1) if l + t <= MAX_TARGET]
    return {
        f"{l}{t}{r}{v}": 2**(t + v) * (1 + ((l, t) != (r, v)))
        for (l, t), (r, v) in combinations_with_replacement(pairs, 2)
        if r - l <= 1
    }


def combine(states):
    for a, b in combinations_with_replacement(sorted(states), 2):
        if marks(a) + marks(b) <= 2:
            yield a, b, states[a] * states[b] * (1 + (a != b))


def four_leaves(shape, mode, inherited):
    l, t, r, v = map(int, shape)
    polynomial = 0
    for z, x, y in product(range(3), repeat=3):
        a, b = l - x - z - inherited, r - y - z - inherited
        if not (0 <= a <= 2 - t and 0 <= b <= 2 - v):
            continue
        if mode == OPPOSITE and abs(l - r - 2 * (x - y)) > 1:
            continue
        weight = CHOICES[z] * CHOICES[x] * CHOICES[y] * CHOICES[a] * CHOICES[b]
        if mode != QUARTER or t:
            weight *= CHOICES[a + t]
        if mode != QUARTER or v:
            weight *= CHOICES[b + v]
        degree = z + x + y + 2 * (a + b) + t + v
        polynomial += weight << (WIDTH * degree)
    return polynomial


def join(left, right, length=MAX_TARGET + 1):
    # At most 126 sites occur in a half. Therefore multiplying packed
    # polynomials with 128-bit digits cannot carry between coefficients.
    return tuple(
        sum((left[h + x] * right[h + x] * CHOICES[x]) << (WIDTH * x)
            for x in range(3) if h + x < len(left)) & MASK
        for h in range(length)
    )


@cache
def tree(shape, mode=RAW):
    if len(shape) == 4:
        return tuple(four_leaves(shape, mode, h) for h in range(MAX_TARGET + 1))
    mid = len(shape) // 2
    return join(tree(shape[:mid], mode), tree(shape[mid:], mode))


def context(quarter, half):
    """Linear score for a 16-leaf subtree against a fixed reference partner."""
    rows = []
    for x in range(3):
        a, b = unpack(tree(quarter)[x]), unpack(tree(half)[0])
        rows.append([CHOICES[x] * sum(a[i] * b[j-i] for i in range(j+1))
                     for j in range(SIZE - x, -1, -1)])
    return rows


def candidates():
    # These choices only reduce the search space. They are unnecessary
    # for the soundness of the final lower bound, which uses selected trees.
    eight = {a+b: w for a, b, w in combine(blocks())}
    c, d = '3030' * 4, '4040' * 4
    refs = [context(a, b) for a in (c, d, '2020' * 4, '5050' * 4)
            for b in (c+c, c+d, d+d)]
    buckets = [[], [], []]
    for a, b, weight in combine(eight):
        polys = [unpack(u) for u in join(tree(a), tree(b), 3)]
        score = max(sum(x*y for p, r in zip(polys, ref) for x, y in zip(p, r))
                    for ref in refs)
        buckets[marks(a+b)].append((score, a+b, weight))
    keep = (210, 155, 135)
    quarters = {a: w for group, k in zip(buckets, keep)
                for _, a, w in sorted(group, reverse=True)[:k]}

    halves = [[], [], []]
    for a, b, w in combine(quarters):
        raw = unpack(join(tree(a), tree(b), 1)[0])
        halves[marks(a+b)].append((raw, a+b, w))
    threshold = 3660 * 10**30
    envelope = [tuple(max(p[i] for p, _, _ in group) for i in range(SIZE+1))
                for group in halves]
    pools = []
    for i, group in enumerate(halves):
        partners = (0, 2) if i == 0 else (2-i,)
        pools.append([(p, a, w) for p, a, w in group
                      if any(convolution_at_size(p, envelope[j]) >= threshold
                             for j in partners)])
    for i, j in ((0, 0), (1, 1), (0, 2)):
        for k, (p, a, w) in enumerate(pools[i]):
            for q, b, v in (pools[j][k:] if i == j else pools[j]):
                raw = convolution_at_size(p, q)
                if raw < threshold:
                    continue
                opp, turn = (convolution_at_size(unpack(tree(a, m)[0]), unpack(tree(b, m)[0]))
                             for m in (OPPOSITE, QUARTER))
                score = 4*raw - 2*opp - 4*turn
                name = min(a, b) + max(a, b)
                yield score, w * v * (1 + (a != b)), raw, opp, turn, name


def orbit(shape):
    """Independently canonicalize an ordered tuple of targets and count its orbit."""
    if len(shape) == 1:
        return shape, 1
    k = len(shape) // 2
    a, n = orbit(shape[:k])
    b, m = orbit(shape[k:])
    return min(a, b) + max(a, b), n * m * (1 + (a != b))


def targets(shape):
    result = []
    for i in range(0, len(shape), 4):
        l, t, r, v = map(int, shape[i:i+4])
        assert t in (0, 1) and v in (0, 1) and abs(l-r) <= 1
        result.extend((l, l+t, r, r+v))
    assert sum(result) % 2 == 0 and min(result) >= 1 and max(result) <= MAX_TARGET
    return tuple(result)


def local_check():
    # Enumerate actual orientations of all 14 ordinary sites in a block.
    counts = Counter()
    for bits in product((0, 1), repeat=14):
        z, x, y, a, b, c, d = (sum(bits[i:i+2]) for i in range(0, 14, 2))
        if b-a not in (0, 1) or d-c not in (0, 1):
            continue
        opposite = abs((a+y) - (c+x)) <= 1
        # The two entries of each pair of bits list opposite sites in the same order.
        quarter = ((a != b or bits[6:8] == bits[8:10])
                   and (c != d or bits[10:12] == bits[12:14]))
        for h in range(MAX_TARGET + 1):
            l, r = h + z + x + a, h + z + y + c
            if not 1 <= min(l, r) or max(l+b-a, r+d-c) > MAX_TARGET:
                continue
            s = f'{l}{b-a}{r}{d-c}'
            for mode, ok in enumerate((True, opposite, quarter)):
                counts[s, h, mode, sum(bits)] += int(ok)
    for s, h, m in product(blocks(), range(MAX_TARGET + 1), MODES):
        assert unpack(tree(s, m)[h]) == tuple(counts[s, h, m, i] for i in range(SIZE+1))
    # Independently check the implication used at a quarter turn.
    for a, b, c, d in product((0, 1), repeat=4):
        if abs(a+b-c-d) <= 1 and abs(a+d-b-c) <= 1 and (a+b+c+d) % 2 == 0:
            assert a == c and b == d


@cache
def direct(shape, mode, h=0):
    if h > MAX_TARGET:
        return ()
    if len(shape) == 4:
        return unpack(four_leaves(shape, mode, h))[:15]
    mid = len(shape) // 2
    coeffs = [0] * (SIZE + 1)
    for x in range(3):
        left = direct(shape[:mid], mode, h+x)
        right = direct(shape[mid:], mode, h+x)
        for i, u in enumerate(left):
            if u:
                for j, v in enumerate(right[:max(0, SIZE + 1 - i - x)]):
                    coeffs[i+j+x] += u * v * CHOICES[x]
    return tuple(coeffs)


def check(use_direct):
    local_check()
    remaining, totals = SLOTS, [0, 0, 0]
    seen, used = set(), Counter()
    for score, w, raw, opp, turn, shape in sorted(candidates(), reverse=True):
        canonical, multiplicity = orbit(targets(shape))
        assert canonical not in seen and multiplicity == w
        seen.add(canonical)
        take = min(w, remaining)
        remaining -= take
        used[marks(shape)] += take
        assert score > 0 and 0 <= max(opp, turn) <= raw
        for m, incidence in enumerate((raw, opp, turn)):
            if use_direct:
                a, b = direct(shape[:32], m), direct(shape[32:], m)
                assert sum(a[i] * b[SIZE-i] for i in range(SIZE+1)) == incidence
            totals[m] += take * incidence
        if not remaining:
            break
    assert remaining == 0 and tuple(totals) == EXPECTED
    assert used == {0: 1421632, 2: 151232}
    assert 4 * (FIBER - 2*SLOTS) >= FIBER-1
    assert 2**30 - 67 * FIBER == 792723456
    covered = 4*totals[0] - 2*totals[1] - 4*totals[2]
    masks = (covered + 127) // 128
    assert masks == 202097880859168663481015848213537401389
    assert (masks - 13) * 2**128 == BOUND
    # 2*252*14*(q-256) > 11772*K^2 + 504*K, where K=floor(q/2^128)+14.
    assert 11772 == 252*64 - 66**2 and 504 == 252*(66-64)
    assert 7056 == 2*252*14
    slope = 11772*masks + 504
    assert slope < 7056 * 2**128
    assert slope * (2**126 + 14) < 7056 * (2**254 - 256)
    prime = 19313 * 2**241 + 1
    assert OLD < prime < BOUND < 2**256
    assert 19313 == 7 * 31 * 89 and pow(3, prime-1, prime) == 1
    assert all(pow(3, (prime-1)//p, prime) != 1 for p in (2, 7, 31, 89))
    g = pow(3, (prime-1)//2**30, prime)
    assert g == 48076662365974735657300358678461679748956150897687402110794535985093324178614
    assert pow(g, 2**29, prime) == prime - 1
    print("orbits, signature counts by number of unequal pairs:", len(seen), dict(used))
    print("incidences, opposite and quarter-turn bounds:", *totals)
    print("covered, common class, strict field cutoff:", covered, masks, BOUND)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--direct', action='store_true', help='repeat with unpacked products')
    options = parser.parse_args()
    if not __debug__:
        raise SystemExit('This certificate requires Python assertions.')
    check(options.direct)
