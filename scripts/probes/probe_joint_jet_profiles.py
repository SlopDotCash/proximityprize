#!/usr/bin/env python3
"""Joint profile and derivative counts in moving-cofactor.md (#4784).

The two distance exclusions at order 256 are inputs from quotient-escape.md.
This replays the arithmetic, path signs, and small tree counts. It does not
run the lattice searches. Use python3 -B with assertions enabled.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS >> 128
DIGITS = ((0, 0), (1, -1), (1, 1), (2, 0))


def check_paths():
    """Recover the integer coefficients directly from v(2b)=(v(b)-v(128-b))/2."""
    vectors = {}
    paths = {}

    def visit(node, sign, ancestors):
        path = ancestors+[(node, sign)]
        if node % 2:
            vectors[node] = {node: Q(1)}
            paths[node] = path
            return
        left, right = node//2, 128-node//2
        visit(left, sign, path)
        visit(right, -sign, path)
        vectors[node] = {leaf: x/2 for leaf, x in vectors[left].items()}
        vectors[node].update({leaf: -x/2 for leaf, x in vectors[right].items()})

    visit(64, 1, [])
    assert set(vectors) == set(range(1, 128)) and len(paths) == 64
    for leaf, path in paths.items():
        assert len(path) == 7
        for depth, (node, sign) in enumerate(path):
            assert 64*path[-1][1]*vectors[node][leaf] == sign*2**depth
    for node, vector in vectors.items():
        height = (node & -node).bit_length()-1
        assert sum(x*x for x in vector.values()) == Q(1, 2**height)
        sign = next(s for path in paths.values() for v, s in path if v == node)
        assert sum(paths[u][-1][1]*x for u, x in vector.items()) == sign
    assert all((i-j) % 2 == 0 for i, j in DIGITS)
    assert sum(Q(1, 2**h) for h in range(7)) == Q(127, 64)


def constant_targets(levels, z=Q(2, 3)):
    """Weighted counts for a common pair of targets on all leaves."""
    current = {(0, 0): Q(1)}
    for _ in range(levels):
        nxt = defaultdict(Q)
        for (a, b), count in current.items():
            for i, j in DIGITS:
                nxt[a+i, 2*b+j] += z**i * count**2
        current = dict(nxt)
    return current


def small_trees():
    """Enumerate literal assignments. Check every joint target, including nonconstant ones."""
    for d in range(1, 4):
        # A binary heap with the root at one. Multiply out 9 per vertex.
        leaves = range(2**(d-1), 2**d)
        paths = [[v >> shift for shift in reversed(range(d))] for v in leaves]
        n = 2**d-1
        counts = defaultdict(int)
        exact = defaultdict(lambda: [0]*(LIMIT+1))
        for digits in product(DIGITS, repeat=n):
            k = sum(i for i, _ in digits)
            key = tuple((sum(digits[v-1][0] for v in path),
                         sum(2**h*digits[v-1][1] for h, v in enumerate(path)))
                        for path in paths)
            counts[key] += 2**k * 3**(2*n-k)
            exact[key][k] += 1
        constant = {key[0]: count for key, count in counts.items() if len(set(key)) == 1}
        assert constant == {key: 9**n * count for key, count in constant_targets(d).items()}
        for key, count in counts.items():
            assert count**len(key) <= prod(constant[pair] for pair in key)
        compare_small_counts(exact.values(), d)
        print("levels, literal assignments, joint targets", d, 4**n, len(counts))


def mask_max():
    """The previous mask-only bound at z=1/2 for t=33 and 34."""
    counts = {0: Q(1)}
    for _ in range(7):
        nxt = defaultdict(Q)
        for a, count in counts.items():
            for i in range(3):
                nxt[a+i] += Q(1, 2)**i * count**2
        counts = dict(nxt)
    return max(counts.values())


def integer_replay():
    """Pull back targets by each possible root digit, clearing 20^2 per vertex."""
    counts = {(0, 0): 1}
    denominator = 1
    for d in range(1, 8):
        out = {}
        for a in range(2*d+1):
            for b in range(1-2**d, 2**d):
                if b % 2:
                    w = 13*20*sum(counts.get((a-1, k), 0)**2 for k in (b//2, b//2+1))
                else:
                    w = (20*counts.get((a, b//2), 0))**2 + (13*counts.get((a-2, b//2), 0))**2
                if w:
                    out[a, b] = w
        counts = out
        denominator = (20*denominator)**2
    return counts, denominator


def sixteen(first):
    """One formal S fixes the optional root, hence also the profile for t=26."""
    t = 26
    r = Q(127*t, 64)
    assert 128 // (128-2*r) == 5
    assert r < Q(29, 4)**2 and (4+Q(29, 4))**2 < 128
    assert 4*t < 135
    z = Q(13, 20)
    counts, denominator = integer_replay()
    table = constant_targets(7, z)
    assert {k: Q(v, denominator) for k, v in counts.items()} == table
    top = max(counts.values())
    assert all(w * 2**(b*b//256) <= top for (a, b), w in counts.items())
    # If more than one S occurs, each exponent average exceeds 16/4-1.
    assert 5 < 2**(16//4-1)
    price = (top * 20**t) // (denominator * 13**t)
    assert price == 550186
    # After each choice of unpaired roots, G(0) lies in the order-256 subgroup.
    assert (BLS-1) % 512 == 0 and t*2+16 == 68
    total = 256*(first + comb(256, 16)*2**16*price)
    assert total == 98342911568553463826869720464804326400
    # Separate input from probe_opposite_jet_split.py, for two opposite poles.
    separate = 512*(82281636715085503103525828871418030 + 26510272879069121588931486578566373)
    assert total+separate == 154044369280760631669407865975196340736 < BUDGET
    print("joint targets, j=16 price, through sixteen, plus opposite split",
          len(table), price, total, total+separate)
    return price, Q(top, denominator)


# Encode a truncated cardinality polynomial as an integer in base 2^32.
# Multiplication does the convolution. A bound on the total mass is
# checked before every stage to rule out carries between coefficients.
LIMIT = 25
BITS = 32
WIDTH = (LIMIT+1)*BITS
CLIP = (1 << WIDTH)-1
ONES = CLIP // ((1 << BITS)-1)


def cumulative(poly):
    return (poly*ONES) & CLIP


def retain(candidates, size):
    """Order by cumulative counts at every offset and threshold simultaneously."""
    # Pack all cumulative vectors, with a guard bit above each 31-bit entry.
    # Numeric descending order visits every possible dominator before its child.
    guard = sum(ONES << (WIDTH*i+BITS-1) for i in range(size))
    survivors = []
    for key in sorted(candidates, reverse=True):
        assert not key & guard
        # No borrow crosses an entry, since the minuend has every guard bit.
        if any((previous-key) & guard == guard for previous in survivors):
            continue
        survivors.append(key | guard)
        # Take first differences to recover the cardinality polynomials.
        rows = []
        for i in range(size):
            sums = (key >> (WIDTH*i)) & CLIP
            poly = (sums-(sums << BITS)) & CLIP
            assert cumulative(poly) == sums
            rows.append(poly)
        yield tuple(rows)


@cache
def frontier(depth, offsets):
    """Simultaneously query a leaf target vector and all its indicated translates."""
    if not depth:
        # The empty path has target (0,0), hit by at most one translate.
        return [tuple(int(a == b) for a in offsets) for b in offsets]

    candidates = set()
    for parity in (0, 1):
        # All unshifted second targets must have the same parity if any
        # translate is realizable. Each offset admits two root digits.
        options = [
            [(a-i, (parity+b-j)//2, i) for i, j in DIGITS if (parity+b-j) % 2 == 0]
            for a, b in offsets
        ]
        assert all(len(row) == 2 for row in options)
        queries = sorted({(x, y) for row in options for x, y, _ in row})
        a0, b0 = queries[0]
        normalized = tuple((x-a0, y-b0) for x, y in queries)
        children = frontier(depth-1, normalized)
        moves = [[(queries.index((x, y)), BITS*i) for x, y, i in row] for row in options]
        largest = max(cumulative(f) >> (BITS*LIMIT) for row in children for f in row)
        assert 2*largest**2 < 1 << (BITS-1)
        for left, right in combinations_with_replacement(children, 2):
            products = [x*y for x, y in zip(left, right)]
            key = 0
            for index, ((u, s), (v, t)) in enumerate(moves):
                poly = ((products[u] << s) + (products[v] << t)) & CLIP
                key |= cumulative(poly) << (WIDTH*index)
            if key:
                candidates.add(key)
    return list(retain(candidates, len(offsets)))


def compare_small_counts(vectors, depth):
    """Check the packed pruning against all literal trees, at every threshold."""
    def partial_sums(vector):
        return tuple(sum(vector[:i+1]) for i in range(LIMIT+1))

    literal = {partial_sums(v) for v in vectors}
    maximal = {v for v in literal if not any(
        w != v and all(x >= y for x, y in zip(w, v)) for w in literal)}
    actual = {partial_sums([(row[0] >> (i*BITS)) % (1 << BITS) for i in range(LIMIT+1)])
              for row in frontier(depth, ((0, 0),))}
    assert maximal == actual


@cache
def literal_constant(d, a, b, n):
    """Independent cardinality replay at the extremal constant target."""
    if n < 0 or a < 0 or a > 2*d or abs(b) >= 2**d:
        return 0
    if d == 0:
        return int(n == 0)
    total = 0
    for i, j in DIGITS:
        if (b-j) % 2 == 0:
            total += sum(literal_constant(d-1, a-i, (b-j)//2, k)
                         * literal_constant(d-1, a-i, (b-j)//2, n-i-k)
                         for k in range(n-i+1))
    return total


def eighteen(rows, price16, top):
    """Apply the joint count to the square of the paired factor at opposite poles."""
    final = frontier(7, ((0, 0),))
    small = max(cumulative(f) >> (BITS*LIMIT) for (f,) in final)
    assert len(final) == 2
    assert small == sum(literal_constant(7, 3, 1, n) for n in range(26)) == 24116
    assert 4*25 < 135 and 128 // (128-2*Q(127*25, 64)) == 4
    # At most one vector has squared norm <=32. Every other vector
    # gives an average exponent >32/4-1 in the integer penalty above.
    assert 4*32 == 128
    large = top // (2**7 * Q(13, 20)**25)
    price18 = small+3*large
    assert (large, price18) == (2793, 32495)

    def choices(j):
        return 256*sum(comb(128, o)*comb(127, j-o)*2**o for o in range(j+1))

    # The ± square roots have equal chord logarithms modulo (p-1)/256.
    assert pow(-1, 256, BLS) == 1
    low = sum(choices(j)*2*c*v*h for j, _, c, v, h in rows) + choices(16)*price16
    assert low == 934426781058517269564826215274442240
    # The at-most-three-pairs sector is the separate opposite-jet replay.
    high = 129762556293443271627580938654788385792
    extra = choices(18)*price18
    assert extra == 20670154533308595014577613106356832000
    assert high+low+extra == 151367137607810383911723377976419660032 < BUDGET
    print("cardinality maximum, j=18 price, combined cost", small, price18, high+low+extra)


def main():
    check_paths()
    small_trees()
    joint = max(constant_targets(7).values())
    plain = mask_max()
    total = 0
    rows = []
    for j in range(0, 15, 2):
        t = (68-j)//2
        radius = 2*t-Q(t*t, 127)
        assert 2*radius < 135
        profiles = 135 // (135-2*radius)
        if t <= 32:
            # Across masks only S-S' is known to lie in the kernel lattice.
            radius_s = Q(127*t, 64)
            assert 2*radius_s < 128
            vectors = 128 // (128-2*radius_s)
            price = joint // (Q(2, 3)**t)
        else:
            # On one mask (S-S')/2 is in the kernel. The orientation is unique.
            assert 4*Q(127*t, 64) < 512
            vectors = 1
            price = plain // (Q(1, 2)**t)
        rows.append((j, t, profiles, vectors, price))
        total += comb(256, j)*2**j * 2*profiles*vectors*price
        print("j, t, profiles, vector factor, price", *rows[-1])
    assert rows[-1] == (14, 27, 3, 6, 846780)
    assert total == 20742555651999903933982717386134700
    assert 512*total == 10620188493823950814199151301700966400 < BUDGET
    print("supports per jet pair", total, "linear cofactor bound", 512*total)
    price16, top = sixteen(total)
    eighteen(rows, price16, top)


if __name__ == "__main__":
    main()
