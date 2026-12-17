#!/usr/bin/env python3
"""Integer checks for cubic-anchor-shortening.md, including full-support controls.

Run from the repository root with python3 -B, without -O. Two existing
stencil replays require assertions. No solver or nonstandard package.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from random import Random

import probe_sixteen_cubic_anchored_prices as prices
import probe_sixteen_cubic_coupled_gram as gram
import probe_sixteen_cubic_matching_prices as matching

if not __debug__:
    raise RuntimeError("Assertions required for the earlier stencil and Gram replays")

TRIPLE = (0, 0, 2, 8, 12, 12)
FIVES = (0, 4, 7, 10, 13, 15)


def affine():
    """Replay the decision tree. Every residual 3-line costs at most 3."""
    def tail(n, s, d, marked=None):
        if n < s:
            return 0
        pair = (n-2)//(s-2)
        cost = pair*comb(n, 2)//comb(s, 2)
        if marked is not None and s > 2:
            # Every label uses at least s-2 unmarked sites. A one-site
            # bound follows by summing pair capacities through a site.
            free = n-marked
            cost = min(cost, free*(pair*(n-1)//(s-1))//(s-2))
            if s > 3:
                cost = min(cost, pair*comb(free, 2)//comb(s-2, 2))
        for j in range(3, min(d, n)+1):
            for r in range(1, (5 if j == 4 else 3)+1):
                for m in range(j+1) if marked is not None else (0,):
                    if marked is not None:
                        if m > min(marked, 2) or j-m > n-marked:
                            continue
                        # Distinct sections require disjoint residual fresh sites.
                        if r*max(0, s-j) > n-j:
                            continue
                        if r*max(0, s-j-(2-m)) > n-marked-(j-m):
                            continue
                    cost = max(cost, r+tail(n-j, s-1, j,
                                           marked-m if marked is not None else None))
        return cost

    assert [tail(*args) for args in [(3, 3, 3), (4, 3, 3), (6, 4, 4),
                                      (7, 4, 3), (10, 5, 4)]] == [3, 4, 6, 7, 11]
    assert tail(10, 5, 3) == 10
    assert (13*3)//5 == 7 and (14*7)//6 == 16
    assert (8*7)//4 == 14
    # The direct recursion forgets earlier marks actually hit by each row.
    # On a marked pair branch use necessary inequalities for a putative 15.
    possibilities = []
    for r in range(1, 6):
        for y in range(3):
            if r*(2+y-2) > 8-(4-y):
                continue
            if r == 5 and y > 1:
                continue
            for z in range(3):
                # Second line size four. A fourth section forbids two marks.
                for t in range(1, 6):
                    if r+t+6 < 15 or (t >= 4 and z >= 2) or (r >= 4 and y >= 2):
                        continue
                    # Six sites with >=4 marks, every support needs both free
                    # points. At five sections their full line must have size 4.
                    if r+t+5 >= 15:
                        assert 6-y-z >= 4
                        # Original 4-core through the pair could involve earlier
                        # sites only if it meets one of the saturated four-lines.
                        assert r == t == 5
                        assert 4+4-1 > 6
                        assert 4*2 > 8-(4-2)
                # Second line size three. Need 5+3+7.
                if r+3+7 < 15:
                    continue
                outside = 8-(4-y)-(3-z)
                if z == 2:
                    assert 3*2 > outside
                    continue
                assert outside <= 3
                assert comb(outside, 2)*2 < 7
                # Third line size three, again must have three sections.
                for v in range(3):
                    left = outside-(3-v)
                    if v == 2 and 3 > left:
                        continue
                    if left <= 1:
                        assert left*3*2 < 4*2
                        continue
                    possibilities.append((r, y, z, v))
    assert not possibilities
    print("affine deletion and two-mark rows: 16, 14")


def no_lift(blocks, m):
    """Try to place a violating multiset of point classes on m actual rows."""
    def rec(idx, used, sums, start):
        if idx == len(blocks):
            return min(sums) >= 5
        w, r = blocks[idx]
        for num, subset in enumerate(combinations(range(m), r)):
            if num < start:
                continue
            pairs = set(combinations(subset, 2))
            if pairs & used:
                continue
            nxt = tuple(a+w*(i in subset) for i, a in enumerate(sums))
            if max(nxt) > 5:  # both exceptional histograms have total exactly 35
                continue
            same = idx+1 < len(blocks) and blocks[idx+1] == blocks[idx]
            if rec(idx+1, used | pairs, nxt, num+1 if same else 0):
                return True
            if not idx:  # permute labels to fix the first block
                break
        return False

    assert sum(w*r for w, r in blocks) == 5*m
    return not rec(0, set(), (0,)*m, 0)


def histogram_replay():
    """Group by frequencies instead of expanding the ordered class lists."""
    def profiles(start, stop, size):
        for bins in product(range(size+1), repeat=stop-start+1):
            if sum(bins) == size:
                yield (sum((i+start)*c for i, c in enumerate(bins)),
                       sum((i+start)*(i+start-1)*c//2 for i, c in enumerate(bins)), bins)

    rows = {(lo, hi, k): list(profiles(lo, hi, k))
            for lo, hi, n in ((0, 3, 13), (1, 3, 6), (1, 5, 4)) for k in range(n+1)}
    checked, failures = 0, []
    for a, b in product(range(5), range(7)):
        c = 13-3*a-2*b
        if c < 0:
            continue
        for u, v, t in rows[1, 5, a]:
            if a >= 2 and t[-1]:
                continue
            for x, y, d in rows[1, 3, b]:
                for hits, common, s in rows[0, 3, c]:
                    # At most 13 sites, each serving at most five users.
                    for m in range(6, 14):
                        if 3*u+2*x+hits < 5*m or 2*(v+y+common) > m*(m-1):
                            continue
                        if a == 1:
                            q = m-u
                            least = sum((j//10) for j in range(5*q))-q*(q-1)//2
                            if y < least or y < 3*least-6*(5-u):
                                continue
                        checked += 1
                        tight = sum(price*count for price, count in zip(TRIPLE[1:], t))
                        if 6*m > 30+y+tight:
                            failures.append((m, t, d, s))
    assert checked == 3097
    assert set(failures) == {
        (7, (0,)*5, (0, 1, 3), (0, 0, 2, 3)),
        (7, (0,)*5, (0, 2, 3), (0, 0, 0, 3)),
    }


def triple_charges():
    """Every remaining incidence histogram at a triple of shortened sites."""
    failed = []
    checked = 0
    for a in range(5):
        for b in range((13-3*a)//2+1):
            for triples in combinations_with_replacement(range(1, 6), a):
                if a > 1 and max(triples) == 5:
                    continue  # saturated six-core meets no other six-core in three
                for doubles in combinations_with_replacement(range(1, 4), b):
                    for singles in combinations_with_replacement(range(4), 13-3*a-2*b):
                        total = 3*sum(triples)+2*sum(doubles)+sum(singles)
                        shared = sum(comb(j, 2) for j in triples+doubles+singles)
                        for m in range(6, total//5+1):
                            if shared > comb(m, 2):
                                continue
                            charge = sum(comb(j, 2) for j in doubles)
                            if a == 1:
                                r = triples[0]
                                q = m-r
                                # Outsiders need 5q hits on 10 sites.
                                lo, extra = divmod(5*q, 10)
                                needed = 10*comb(lo, 2)+extra*lo-comb(q, 2)
                                if charge < needed+2*max(0, needed-3*(5-r)):
                                    continue
                            checked += 1
                            rebate = sum(TRIPLE[j] for j in triples)
                            assert rebate <= 2*sum(triples)+4*a
                            if charge+rebate < 6*(m-5):
                                assert not triples and m == 7, (triples,doubles,singles,m,charge,rebate)
                                blocks = sorted([(2, j) for j in doubles] +
                                                [(1, j) for j in singles], reverse=True)
                                assert no_lift(blocks, m)
                                failed.append((doubles, singles))
    assert set(failed) == {((2, 3, 3, 3), (2, 2, 3, 3, 3)),
                           ((2, 2, 3, 3, 3), (3, 3, 3))}
    assert checked == 3097
    histogram_replay()
    print("triple profiles", checked, "relaxations with no incidence lift", failed)


def weak():
    gram.twelve_core_obstruction()
    # Retain exactly 67 labels if more were available.
    m = 67
    slack = comb(16, 2)*16-m*comb(8, 2)
    assert slack == 44
    for sat in range(4, 12):
        assert 15*sat-2*comb(sat, 2) > slack
    for sat in range(4):
        assert 75-3*comb(5, 2)+2*sat > slack+comb(sat, 2)
    # Any 8-support has <=8 local five-cores or one six-core and <=4
    # local five-cores (the other's intersection with that six-core is 3).
    assert 8*((8-1)//2)//3 == 8 and comb(6, 2)//3 == 5
    assert 6*((6-1)//2)//3 == 4
    gaps = []
    for sat in range(4):
        for six in range(sat, 5):
            reserved = 15*six - 3*comb(six, 2) - comb(sat, 2)
            for count in range(slack//8+1):
                for lengths in combinations_with_replacement(range(9, 17), count):
                    if reserved + sum(comb(x, 2)-28 for x in lengths) > slack:
                        continue
                    lo = 6*((m-count)*56+sum(comb(x, 3) for x in lengths)-5*560)
                    hi = 80*(m-count)+80*six
                    for x in lengths:
                        # A 5-core spends five 4-sets, a 6-core spends fifteen.
                        hi += max(10*((comb(x, 4)-15*r)//5)+40*r
                                  for r in range(six+1))
                    assert lo > hi, (sat, six, lengths, lo, hi)
                    gaps.append(lo-hi)
    assert (len(gaps), min(gaps)) == (55, 32)
    print("weak contradiction", len(gaps), "integer profiles, minimum slack", min(gaps))


def long_limit(m):
    # On nine sites the complements of six-cores are disjoint.
    # On ten or eleven they share no pair or triple respectively.
    return {9: 3, 10: 7, 11: 16}.get(m, comb(m, 4)//15)


def credit(m, q):
    """Reserve the extra triple income from each long support."""
    def five(r):
        return (84-19*r)//4 if m == 9 else (comb(m, 4)-15*r)//5
    hi = long_limit(m)
    limit = min(q, hi)
    base = 70+6*(comb(m, 3)-56)
    cost = max(10*five(i)+40*i for i in range(limit+1))
    # Replay all discarded low-multiplicity six-core counts explicitly.
    assert cost == max(10*five(i+j)+40*i+20*j
                       for i in range(limit+1) for j in range(hi-i+1))
    return base-cost


def guarded_weak():
    """Refined contradiction at 66 with both local matching certificates."""
    assert all(matching.P % d for d in range(2, 257))
    assert pow(matching.Z, 8, matching.P) == matching.P-1
    matching.exclude_eight_five_cores()
    matching.matching_prices()
    for r in range(1, 6):
        for short in range(r+1):
            if r == 5 and short != 5:
                continue
            extra = 20*TRIPLE[r]+10*FIVES[short]-70*short
            assert extra <= (0, 0, 0, 50, 90, 40)[r]+(20 if r <= 2 else 40)*(r-short)
    assert comb(9, 3) == 84 and comb(3, 2)*6+1 == 19
    assert [long_limit(m) for m in range(9, 15)] == [3, 7, 16, 33, 47, 66]
    slack = 120*16-66*28
    need = 6*(66*56-5*560)-70*66
    assert slack == 72 < comb(15, 2)-28 and need == 756
    lengths = [(xs, sum(comb(m, 2)-28 for m in xs))
               for n in range(slack//8+1)
               for xs in combinations_with_replacement(range(9, 15), n)]
    profiles = []
    for p in range(12):  # critical, including v saturated
        cover = 15*p-comb(p, 2)
        for q in range(comb(16, 4)//15-p+1):  # additional cores with >=3 users
            # Keep the largest Cauchy bound among all initial segments.
            if p+q:
                total = 15*(p+q)
                squares = total+2*(comb(p+q, 2)+2*comb(q, 2))
                cover = max(cover, (total*total+squares-1)//squares)
            for v in range(p+1):
                reserve = max(2*cover-15*v, v*(16-v))
                if reserve > slack:
                    continue
                for xs, cost in lengths:
                    if cost+reserve > slack:
                        continue
                    slots = sum(min(q, long_limit(m)) for m in xs)
                    for mixed in range(min(q, slots)+1):
                        if 4*p+v+3*q+mixed > 66-len(xs)+slots:
                            continue
                        extra = 90*p-50*v+50*q+40*mixed-sum(credit(m, q) for m in xs)
                        assert extra < need
                        profiles.append((extra, p, v, q, mixed, xs, cover, reserve))
    assert max(profiles) == (742, 10, 10, 5, 3, (9,), 107, 64)
    print("guarded weak contradiction", len(profiles), "profiles, minimum slack", need-742)


def guarded_rich():
    """Triple anchors among the exterior sites of a head with all nine sections."""
    # On five distinct marks, complements of triples are disjoint pairs.
    ts = list(map(set, combinations(range(5), 3)))
    assert not any(all(len(x & y) <= 1 for x, y in combinations(family, 2))
                   for family in combinations(ts, 3))
    # The 7-point case. Each pair appears exactly once at equality.
    # Verify the Fano incidences for every labeling by completing pairs.
    def planes(rows, remaining):
        if not remaining:
            yield rows
            return
        a, b = min(remaining)
        for i in set(range(7))-{a, b}:
            row = frozenset((a, b, i))
            pairs = set(combinations(sorted(row), 2))
            if pairs <= remaining:
                yield from planes(rows+[row], remaining-pairs)

    count = 0
    for rows in planes([], set(combinations(range(7), 2))):
        count += 1
        u, v, w = next(t for t in combinations(range(7), 3) if set(t) not in rows)
        def third(a, b):
            row = next(row for row in rows if {a, b} <= row)
            return next(iter(row-{a, b}))
        d, e, f = third(u, v), third(u, w), third(v, w)
        assert {d, e, f} in rows and third(u, f) == third(v, e) == third(w, d)
    assert count == 30
    assert 5*(5-2) > 13-2 and 5*(5-3) == 13-3
    assert max((s+large) for s in range(58) for large in range(39)
               if 10*s+15*large <= 36*16 and 10*s <= 6*84+4*11) == 56
    assert max((s+large) for s in range(21) for large in range(33)
               if s+3*large <= 6*16) <= 47
    assert max((715-35*h)//15+3*h+14 for h in range(3, 6)) == 65
    assert 16+2*8+1 <= 65
    print("guarded rich cases: 30 labeled Fano patterns, exterior triple cutoffs")


def triple_gram():
    d = (0, 4, 4, 1, 4, 1, 1, 1)
    es = gram.admissible_types(d)
    marked = [e for e in es if e[3]+e[5]+e[6] == 1]
    assert (len(es), len(marked)) == (6, 3)
    val = {e: sum(gram.orbit_kernel(d, e, f) for f in marked)/3 for e in es}
    assert set(val.values()) == {Q(11885, 5664), Q(26135, 11328)}
    assert sum(val[e] for e in marked)/3 == min(val.values())
    assert gram.U/min(val.values()) < 35
    cells = [i for i, n in enumerate(d) for _ in range(n)]
    literal = {e: [] for e in es}
    for support in combinations(range(16), 8):
        typ = tuple(sum(cells[i] == j for i in support) for j in range(8))
        if typ in literal:
            literal[typ].append(set(support))
    for e in es:
        s = literal[e][0]
        assert sum(sum(gram.price(len(s & t)) for t in literal[f])/len(literal[f])
                   for f in marked)/3 == val[e]


def rich():
    triples = prices.pattern_coverage()
    triple_gram()
    for d, stencil in prices.CERTIFICATES:
        prices.population_check(d, stencil)
        prices.literal_check(d, stencil)
        if d in triples:
            old = prices.weight(d, stencil)//prices.SCALE
            if max(d[3], d[5], d[6])+d[7] == 3:
                assert old + 11 + 9 <= 66
            elif d == (0, 4, 4, 1, 4, 1, 1, 1):
                assert 34 + 27 <= 66
            else:
                assert old + 27 <= 66
    for t in range(4):
        cells = [0]*(2+t) + [1]*(7-t) + [2]*(7-t) + [3]*t
        n = 2+t
        def price(x, y):
            if x == y == 0:
                return 20
            if {x, y} == {1, 2}:
                return 8
            return 9 if min(x, y) == 0 and max(x, y) in (1, 2) else 0
        def total(s):
            return sum(price(cells[i], cells[j]) for i, j in combinations(s, 2))
        for s in combinations(range(16), 8):
            if all(sum(bool(cells[i] & h) for i in s) <= 3 for h in (1, 2)):
                assert total(s) >= 200
        cap = 320*comb(n, 2)+14*(8*(7-t)**2+18*(7-t)*n)
        # Second invoice replay by the four cell populations.
        for a, b, c, d in product(range(n+1), range(8-t), range(8-t), range(t+1)):
            if a+b+c+d == 8 and max(b, c)+d <= 3:
                assert 20*comb(a, 2)+8*b*c+9*a*(b+c) >= 200
        assert cap == sum(price(x, y)*(16 if x == y == 0 else 14)
                          for x, y in combinations(cells, 2))
        assert cap//200 + (11 if t == 3 else 18) <= (66 if t == 2 else 65)
    assert comb(9, 2)*16//10+9 <= 66
    assert (6*14+2*14)//3 + 22 <= 66
    print("rich branches and literal stencils verified")


def interpolate(p, xs, rows, anchor, i):
    return tuple(sum(rows[a][e]*prod((xs[i]-xs[b])*pow(xs[a]-xs[b], -1, p) % p
                                    for b in anchor if b != a)
                     for a in anchor) % p for e in (0, 1))


def shortened(p, xs, rows, anchor):
    return {i: tuple((u-v)*pow(prod(xs[i]-xs[a] for a in anchor), -1, p) % p
                     for u, v in zip(rows[i], interpolate(p, xs, rows, anchor, i)))
            for i in rows if i not in anchor}


def candidate(p, xs, rows, basis, i):
    u, v = rows[i]
    a, b = interpolate(p, xs, rows, basis, i)
    x, y = (u-a) % p, (v-b) % p
    return None if x == y == 0 else ((-x*pow(y, -1, p)) % p if y else p)


def witness():
    # Reconstruct the two exterior decoders independently over F_65537.
    p = 65537
    xs = [pow(3, 4096*i, p) for i in range(16)]
    assert len(set(xs)) == 16 and xs[8] == p-1
    c, d = xs[2], xs[9]
    def a(x):
        return (x-xs[7])*(x-xs[1]) % p
    def b(x):
        return (x-xs[15])*(x-xs[6]) % p
    s, t, z = b(c)*a(d), b(d)*a(c), (c-d)*a(c)*a(d)
    owners = [None, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0]
    rows = {}
    for i in range(1, 16):
        x = xs[i]
        heads = [(0, 0), (a(x)*(s*(x-d)-t*(x-c)), a(x)*(c*s*(x-d)-d*t*(x-c))),
                 (z*b(x), z*x*b(x))]
        rows[i] = tuple(v % p for v in heads[owners[i]])
    eqs = []
    for support in [(2, 3, 11, 12, 13, 14, 15), (5, 6, 9, 10, 11, 12, 13)]:
        basis = support[:4]
        label = candidate(p, xs, rows, basis, support[4])
        assert label is not None and label != p
        u, v = interpolate(p, xs, rows, basis, 0)
        eqs.append((label, (u+label*v) % p))
    (a0, b0), (a1, b1) = eqs
    y = (b0-b1)*pow(a0-a1, -1, p) % p
    rows[0] = ((b0-a0*y) % p, y)
    return p, xs, rows


def control(p, xs, rows, k, t):
    selected = {}
    for basis in combinations(rows, k):
        groups = {}
        for i in rows:
            groups.setdefault(candidate(p, xs, rows, basis, i), set()).add(i)
        core = groups.pop(None)
        for g, fresh in groups.items():
            if len(core | fresh) >= t:
                selected[g] = core | fresh
    for b in range(k):
        for anchor in combinations(rows, b):
            short = shortened(p, xs, rows, anchor)
            if b:
                assert short == shortened(p, xs, shortened(p, xs, rows, anchor[:-1]), anchor[-1:])
            chosen = {g: E for g, E in selected.items() if set(anchor) <= E}
            degrees = [sum(i in E for E in chosen.values()) for i in short]
            assert sum(degrees) == sum(len(E)-b for E in chosen.values())
            assert (t-b)*len(chosen) <= sum(degrees)
            for g, E in chosen.items():
                basis = sorted(E-set(anchor))[:k-b]
                values = {i: candidate(p, xs, short, basis, i) for i in short}
                assert g in values.values()
                assert {i for i in short if values[i] in (None, g)} == E-set(anchor)
    return len(selected)


def main():
    affine()
    triple_charges()
    weak()
    rich()
    p, xs, uv = witness()
    assert control(p, xs, uv, 4, 8) == 29
    rng = Random(4785)
    for k in (2, 3, 4):
        for q in (17, 97, 65537):
            sample = {i: (rng.randrange(q), i**(k-1) % q) for i in range(10)}
            # Infinity is nonjoint on the entire grid when the first row fails.
            assert control(q, list(range(10)), sample, k, k+1) >= 1
    print("29-label control and successive shortening at dimensions 2, 3, 4 passed")
    print("verified integer consequences for M8 <= 66 under the written geometry")
    guarded_weak()
    guarded_rich()
    print("M8 <= 65 on smooth cosets in char 0 or p^b > 2^160, with written transfer")


if __name__ == "__main__":
    main()
