#!/usr/bin/env python3
"""Query-only randomness for a complete RS fold chain. See deep-fold-queries.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import prod

from probe_deep_listfold import N, PROFILES, ROWS

PAIR_BITS = 29
M = 1 << PAIR_BITS


def rem(u, v):
    while u.bit_length() >= v.bit_length():
        u ^= v << (u.bit_length() - v.bit_length())
    return u


@cache
def modulus(m):
    """First monic irreducible of degree m in binary coefficient order."""
    assert 2 <= m <= 14
    for u in range((1 << m) + 1, 2 << m, 2):
        if all(rem(u, v) for v in range(2, 2 << (m // 2))):
            return u
    raise ArithmeticError("irreducible not found")


def mul(x, y, m):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        y >>= 1
    return rem(out, modulus(m))


def increment(bits, m, x, y):
    """Binary coordinates of (y, xy, ...), truncated at the high end."""
    assert 0 <= x < 1 << m and 0 < y < 1 << m
    word = 0
    for offset in range(0, bits, m):
        word |= y << offset
        y = mul(x, y, m)
    return word % (1 << bits)


def step(seed, bits, m, projective):
    """Optionally add the projective evaluation at infinity."""
    q = 1 << m
    seed, x = divmod(seed, q + projective)
    seed, y = divmod(seed, q-1)
    if x == q:
        return seed, ((y+1) << (((bits-1)//m)*m)) % (1 << bits)
    return seed, increment(bits, m, x, y+1)


def walk(seed, bits, m, length, projective=False):
    """Return pair positions. Feed an unsigned uniform fixed-width bit string."""
    assert seed >= 0 and length > 0
    seed, first = divmod(seed, 1 << bits)
    result = [first]
    for _ in range(length-1):
        seed, delta = step(seed, bits, m, projective)
        result.append(result[-1] ^ delta)
    return result


def sizes(n, t):
    q, r = divmod(n, t)
    return [q+1] * r + [q] * (t-r)


def stratified(seed, bits, length):
    """Contiguous disjoint strata of the permuted pair positions."""
    assert seed >= 0 and 1 <= length <= 1 << bits
    out = []
    start = 0
    for size in sizes(1 << bits, length):
        seed, index = divmod(seed, size)
        out.append(start + index)
        start += size
    return out


def reverse(x, bits):
    return int(f"{x:0{bits}b}"[::-1], 2)


def path(pair, folds):
    """Two positions in each upper oracle, then the base position."""
    assert 0 <= pair < M and 1 <= folds <= PAIR_BITS
    return [(2*(pair >> i), 2*(pair >> i)+1) for i in range(folds)], pair >> (folds-1)


def fixed_bits(population, bound, goal):
    """Include modulo bias, without an unbounded rejection loop."""
    assert 0 < bound < goal < 1
    bits = (population - 1).bit_length()
    while True:
        total = 1 << bits
        max_count = (total + population - 1) // population
        if bound * population * max_count <= goal * total:
            return bits
        bits += 1


def walk_cost(bits, good, goal, m, t):
    q = 1 << m
    r = (bits + m-1)//m
    lam = Q(r-2, q-1)
    assert 2 <= r <= q and 0 <= lam < 1
    alpha = Q(good, 1 << bits)
    contraction = alpha + (1-alpha)*lam
    length = t
    bound = alpha * contraction**(t-1)
    while bound >= goal:
        length += 1
        bound *= contraction
    population = (1 << bits) * (q * (q-1))**(length-1)
    best = None
    while best is None or (population-1).bit_length() < best[0]:
        cost = fixed_bits(population, bound, goal)
        best = min(best or (cost, length, m), (cost, length, m))
        length += 1
        bound *= contraction
        population *= q * (q-1)
    return best


def projective_walk(seed, bits, length, m, plus):
    """Run the mixed-degree walk, with the larger degrees last."""
    assert seed >= 0 and 0 <= plus < length
    seed, start = divmod(seed, 1 << bits)
    out = [start]
    for i in range(1, length):
        seed, delta = step(seed, bits, m + (i >= length-plus), True)
        out.append(out[-1] ^ delta)
    return out


def mixed(bits, good, goal, t):
    """Try two adjacent field degrees and up to twice the baseline checks."""
    alpha = Q(good, 1 << bits)
    candidates = []
    for m in range(4, 14):
        tables = []
        for d in (m, m+1):
            q, r = 1 << d, (bits+d-1)//d
            assert 2 <= r <= q
            degree = q*q - 1
            lam = Q(q*(r-1) - (q+1), degree)
            a = alpha + (1-alpha)*lam
            assert 0 < a < 1
            table = [(Q(1), 1)]
            for _ in range(2*t):
                s, n = table[-1]
                table.append((s*a, n*degree))
            tables.append(table)
        L, R = tables
        assert L[1][0] > R[1][0]
        for length in range(t, 2*t+1):
            k = length - 1
            if alpha*R[k][0] >= goal:
                continue
            lo, hi = -1, k
            while lo+1 < hi:
                x = (lo+hi)//2
                if alpha*L[k-x][0]*R[x][0] < goal:
                    hi = x
                else:
                    lo = x
            # Modulo bias may make an extra high-degree step profitable.
            best = None
            for x in range(hi, k+1):
                total = (1 << bits) * L[k-x][1] * R[x][1]
                if best and (total-1).bit_length() >= best[0]:
                    break
                cost = fixed_bits(total, alpha*L[k-x][0]*R[x][0], goal)
                best = min(best or (cost, x), (cost, x))
            candidates.append((best[0], length, m, best[1]))
    few = min(row for row in candidates if 10*row[1] <= 11*t)
    all_steps = min(candidates)
    for cost, length, m, plus in [few, all_steps]:
        out = projective_walk((1 << cost)-1, bits, length, m, plus)
        assert len(out) == length and all(0 <= x < 1 << bits for x in out)
    return few, all_steps


def expansion():
    """A pencil of scalar RS messages can lose all its expansion on prescribed sites."""
    p, n, d = 17, 16, 7
    support = range(1, n+1)
    roots = range(1, d+1)
    value = [prod(x-a for a in roots) % p for x in support]
    slope = [sum(prod(x-a for a in roots if a != b) for b in roots) % p for x in support]
    for size in range(2, p+1):
        ordinary = [{lam*v % p for lam in range(size)} for v in value]
        jets = [{(lam*v % p, lam*w % p) for lam in range(size)}
                for v, w in zip(value, slope, strict=True)]
        assert sum(map(len, ordinary)) == size*n - (size-1)*d
        assert sum(map(len, ordinary[:d])) == d
        assert sum(map(len, ordinary[d:])) == (n-d)*size
        assert sum(map(len, jets)) == n*size
    print("16 pencils, 7 prescribed collisions, full expansion with first derivatives")


def controls():
    for m in range(4, 15):
        q = 1 << m
        assert modulus(m).bit_length() == m+1
        # The folding pairs are siblings after bit reversal at every length.
        for j in (0, 1, 3, 13 % (q//2), q//2 - 1):
            assert reverse(j, m) // 2 == reverse(j, m-1)
            assert reverse(j, m) ^ 1 == reverse(j+q//2, m)
    for u in (0, 1, 2, 713, M-1):
        pairs, base = path(u, 24)
        for j, (x, y) in enumerate(pairs):
            assert x + 1 == y and x % 2 == 0
            assert reverse(x, 30-j) % (1 << (29-j)) == reverse(x//2, 29-j)
            if j:
                assert pairs[j-1][0]//2 in (x, y)
        assert base == pairs[-1][0]//2
    # All sets of good pair positions on the 8-state cube. Three checks
    # with nonzero y in F_4 have nonconstant eigenvalues at most zero.
    bits, m, t = 3, 2, 3
    walks = [walk(i, bits, m, t) for i in range(8*12**2)]
    strata = [stratified(i, bits, t) for i in range(18)]
    assert len(set(map(tuple, strata))) == 18
    for mask in range(256):
        good = mask.bit_count()
        a = sum(all((mask >> x)&1 for x in row) for row in walks)
        b = sum(all((mask >> x)&1 for x in row) for row in strata)
        assert Q(a, len(walks)) <= Q(good, 8)**3
        assert b <= prod(sizes(good, 3))
    projective = [walk(i, bits, m, t, True) for i in range(8*15**2)]
    for mask in range(256):
        good = mask.bit_count()
        a = sum(all((mask >> x)&1 for x in row) for row in projective)
        rate = Q(good, 8)
        assert Q(a, len(projective)) <= rate * (rate - (1-rate)/15)**2
    print("256 good sets, 1152 affine and 1800 projective walks, 18 stratified choices per set")
    # Check every character in small binary models, with a truncated last block.
    for bits, m in ((3, 2), (8, 3), (11, 4)):
        q = 1 << m
        r = (bits+m-1)//m
        for proj in (False, True):
            size = (q+proj)*(q-1)
            deltas = [step(i, bits, m, proj)[1] for i in range(size)]
            bound = q*(r-1) - (q+proj)
            vals = [size - 2*sum((v & x).bit_count() % 2 for x in deltas)
                    for v in range(1, 1 << bits)]
            assert max(vals) <= bound
    expansion()


def plans(den, errors, t):
    good = (N-errors-1)//2
    goal = Q(N-errors, N)**t
    assert N == 2*M and 0 < goal < Q(1, 2**128)
    S, A = prod(sizes(M, t)), prod(sizes(good, t))
    strat = fixed_bits(S, Q(A, S), goal)
    options = [walk_cost(PAIR_BITS, good, goal, m, t) for m in range(4, 15)]
    best = min(options)
    small = min(row for row in options if 10 * row[1] <= 11 * t)
    for cost, length, m in (best, small):
        assert cost < strat < t*PAIR_BITS <= t*30
        pairs = walk((1 << cost)-1, PAIR_BITS, m, length)
        assert len(pairs) == length and all(0 <= x < M for x in pairs)
    print(f"1/{den} | {t} | {30*t} | {PAIR_BITS*t} | {strat} | {small} | {best}")
    new = mixed(PAIR_BITS, good, goal, t)
    print(" mixed projective", *new)
    return strat, small, best, new


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    controls()
    print("rate | queries | independent bits | pairs | strata | walk +10% | fewest walk bits")
    print("pinned radii")
    for row, t in zip(ROWS, (229, 111, 74, 55), strict=True):
        plans(row["den"], row["floor"]-1, t)
    print("weighted radii")
    for p, t in zip(PROFILES[-4:], (215, 104, 69, 52), strict=True):
        plans(p[2], p[5], t)
