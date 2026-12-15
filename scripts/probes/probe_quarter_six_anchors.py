#!/usr/bin/env python3
"""Reproduce the second-prime quarter-rate six-anchor list witness."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from math import comb
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from probe_oriented_fiber_lists import oriented_counter
from probe_quarter_coset_lists import require
from probe_rotated_locator_union import LENGTH, PRIMES, check_signed_factors

ANCHORS = (0, 16, 32, 48, 1, 33)
# Low bit selects zero-based candidate 6186 after the unconditional prefix.
BITS = (
    '9000c0000000000030f000404f205500000f80000faa06665009a0c1419bc201600027c9a56'
    '7e44059659096c0027da41954157ea9943e98f9a595af65565fa56ae67d641994999f5ef65f'
    'a9dd5f5fe5bd686fa6f5ffffebdb0f5095e7ff96f6f56ffffd7ff27e8ffff197ff5f5f6a915'
    '76ffd7fd7eaabfda6a4a655ff3366a33fd7faf5f3fffe3ffffffffffff3ccff3cc3c3fffffc'
    '35fffffffff53f0fff3fe0f5fffec7fff3ea0cbff87ff8aacbfff3eb5ad1f6e57f05f5fea57'
    'e81fdbf75f3fdfdcfcfffffff3fff3ffffffffc33fffc3fffffffffffffffffffffffffffff'
    'ffffffffffff03fffffe7ffffffffffff9fe1ffffffffffffffffffffffffffffffffffffe1'
    'fffffffffffffffffe'
)
DIGIT = (1 << 64) - 1
MASK = (1 << (64*18)) - 1
CUTOFF = 14_700_000
SINGLES = (430759057, 430790985, 430821263, 430819238, 212603016, 237874653)
PAIRS = (499900, 7788483, 497386, 87177, 98725, 499820, 7817338, 86954, 98426,
         497913, 87107, 98579, 87380, 98910, 8025309)
MULTIPLICITY = (2121480609, 25847493, 146723, 11880, 742, 203)


def leaves(i):
    return [i] if i%2 else leaves(i//2)+leaves((64-i)//2)


def shifted(v, r):
    return tuple(x+r for x in v)


@cache
def half(caps):
    """Unsigned populations packed by size, keeping one order for identical children."""
    # All interior nodes below the root have both orientations available.
    # A coefficient counts subsets of at most 30 elements in either half.
    if len(caps) == 1:
        return {(i,): comb(caps[0], i) << (64*i) for i in range(caps[0]+1)}
    s = len(caps)//2
    left = half(caps[:s])
    right = half(caps[s:])
    out = {}
    for a, u in left.items():
        for b, v in right.items():
            if caps[:s] == caps[s:] and a > b:
                continue
            w = a+b
            uv = u*v
            for t in range(3):
                value = (uv*comb(2,t) << (64*t)) & MASK
                if value:
                    key = shifted(w,t)
                    out[key] = out.get(key,0)+value
    return out


@cache
def expand(caps, v):
    if len(v) == 1:
        return (v,)
    s = len(v)//2
    out = set()
    for a in expand(caps[:s], v[:s]):
        for b in expand(caps[s:], v[s:]):
            out.add(a+b)
            if caps[:s] == caps[s:]:
                out.add(b+a)
    return tuple(out)


def extend(caps, root):
    out = {}
    for v, weight in half(caps).items():
        for t in range(root+1):
            key = shifted(v,t)
            if key not in out:
                out[key] = [0]*(root+1)
            out[key][t] = weight
    return out


def maximum(side):
    """An upper bound on every complementary size profile for each root choice."""
    return [sum(max((x >> (64*i)) & DIGIT for x in row) << (64*i) for i in range(18))
            for row in zip(*side.values())]


def score(left, right):
    return sum(comb(len(left)-1,t)*((a*b >> (64*(17-t))) & DIGIT)
               for t, (a,b) in enumerate(zip(left,right)))


@cache
def candidates(caps, root, parity):
    left, right = extend(caps[:8],root), extend(caps[8:],root)
    ml, mr = maximum(left), maximum(right)
    a1 = [(w,v) for w,v in left.items() if score(v,mr) >= CUTOFF]
    a2 = [(w,v) for w,v in right.items() if score(v,ml) >= CUTOFF]
    out = set()
    for a,u in a1:
        for b,v in a2:
            if sum(a+b)%2 == parity and score(u,v) >= CUTOFF:
                for first in expand(caps[:8], a):
                    for second in expand(caps[8:], b):
                        out.add(first + second)
    return sorted(out)


@cache
def census(blocked, parity):
    caps = tuple((i not in blocked) + (64-i not in blocked) for i in leaves(16))
    root = (16 not in blocked) + (48 not in blocked)
    require(blocked.issuperset({0, 32}) and
            all(j % 2 or j % 16 == 0 for j in blocked), "unexpected interior restrictions")
    pool = candidates(caps, root, parity)
    require(len(pool) == (1080 if root == 0 else 510), "unsigned candidate count")
    count = oriented_counter(64, 17, blocked)
    return [(v, count(v)) for v in pool]


def selection():
    ranked = []
    for a in ANCHORS:
        blocked = frozenset((b-a) % 64 for b in ANCHORS)
        residue = (29 - 17*a) % 64
        for v, row in census(blocked, residue % 2):
            for e in (residue, residue+64):
                if row[e]:
                    ranked.append((row[e], v, e, a))
    ranked.sort(reverse=True)
    mask = int(BITS, 16)
    require(len(ranked) == 10680 and mask.bit_length() == 2172 and
            mask.bit_count() == 1500, "candidate ranks")
    selected = ranked[:6186] + [ranked[6186+i] for i in range(mask.bit_length()) if mask >> i & 1]
    sizes = tuple(sum(b == a for _, _, _, b in selected) for a in ANCHORS)
    weights = tuple(sum(w for w, _, _, b in selected if b == a) for a in ANCHORS)
    require(sizes == (1537, 1537, 1537, 1537, 718, 820) and weights == SINGLES,
            "signed selection")
    return selected, sizes


def verify_union(binary, selected):
    request = "".join(" ".join(map(str, (a, e, w, *v))) + "\n" for w, v, e, a in selected)
    result = run([binary], input=request, stdout=PIPE, check=True, text=True)
    lines = result.stdout.splitlines()
    pairs = [tuple(map(int, line.split())) for line in lines[:15]]
    indices = [(a, b) for i, a in enumerate(ANCHORS) for b in ANCHORS[i+1:]]
    require(pairs == [(*ij, count) for ij, count in zip(indices, PAIRS, strict=True)],
            "pair intersections")
    # A support hitting j anchors occurs once in each of the buckets 0 through j-1.
    later = list(map(int, lines[15:-1]))
    minimum = int(lines[-1])
    require(later[0]-minimum < 2**31, "exclusive supports")
    print(f"Smallest exclusive class has {minimum} supports.")
    require(len(later) == 6 and sum(later) == sum(SINGLES), "later-hit census")
    require(tuple(x-y for x, y in zip(later, later[1:]+[0], strict=True)) == MULTIPLICITY,
            "multiplicities")
    require(sum(i*n for i, n in enumerate(later)) == sum(PAIRS), "pair moment")
    return later[0]


def main():
    prime = PRIMES[1]
    check_signed_factors(prime, 64)
    selected, sizes = selection()
    h = LENGTH // 64
    gain = (5*h+1) // len(selected)
    require(max(sizes)*gain <= h and len(selected)*gain+h-1 <= 6*h, "site capacities")
    with TemporaryDirectory() as temp:
        binary = Path(temp) / "six"
        run(["c++", "-std=c++20", "-O3", str(Path(__file__).with_suffix(".cpp")),
             "-o", str(binary)], check=True)
        distinct = verify_union(binary, selected)
    errors = LENGTH-18*h+1-gain
    budget = prime // 2**128
    require((distinct, gain, errors) == (2147487650, 10914, 771741023), "witness totals")
    require(distinct > budget and sum(SINGLES)-sum(PAIRS) < budget, "strict list budget")
    print(f"{len(selected)} modes, {sum(SINGLES)} incidences, {sum(PAIRS)} pair overlaps.")
    print(f"{distinct} distinct selected words at {errors} errors, {distinct-budget} over budget.")


if __name__ == "__main__":
    main()
