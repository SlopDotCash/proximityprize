"""Check a five-row certificate after assigning query sites.

The finite certificate is the single set RESERVE. Everything else is
derived, including the pair covers for all targets. No search for a field
collision is needed. All sums use exponent coordinates.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from probe_list_separated_marks import LABELS, check, plain
from probe_list_six_chords import four_class

# Double these to obtain the actual exponents.
RESERVE = (
    9, 18, 22, 23, 24, 25, 26, 28, 32, 36, 38, 41, 42, 46, 55, 63,
    65, 66, 67, 72, 83, 91, 94, 98, 101, 103, 104, 109, 120, 125, 126,
)


def pad():
    residues = {a % 64 for a in RESERVE}
    check(len(residues) == 31 and 0 not in residues and 32 in residues)
    check(residues == {-a % 64 for a in RESERVE})
    free = {a for a in LABELS if a % 2 or (a//2) % 64 not in residues}
    check(len(free) == 192)
    groups = sorted({min(four_class(a)) for a in free})
    check(len(groups) == 48 and sum(a % 2 for a in groups) == 32)
    check(all(four_class(a) <= free and len(four_class(a)) == 4 for a in groups))

    masks = {}
    for omit in combinations(RESERVE, 3):
        target = 2*((sum(RESERVE)-sum(omit)) % 128)
        if target in masks:
            continue
        kept = {2*a for a in RESERVE if a not in omit}
        pairs = {sum(p) % 256: set(p) for p in combinations(sorted(kept), 2)}
        if len(pairs) < 128:
            continue
        triples = {sum(p) % 256: set(p) for p in combinations(sorted(kept), 3)}
        check(set(triples) == set(pairs) == set(range(0, 256, 2)))
        check(plain(kept) and len(kept) == 28 and kept <= LABELS)
        check(not any(a in free or a ^ 128 in free for a in kept))
        check(sum(kept) % 256 == target)
        masks[target] = kept, pairs, triples
    check(len(masks) == 128)
    print("All 128 even totals, each with full pair and triple coverage")
    return masks, groups


def interval_basis():
    extras = [11, 21, 31, 41, 51, 58]
    p = {32+a for a in [*range(-5, 6), 30, 34, *extras, *(-b for b in extras)]}
    residues = {a % 64 for a in p}
    check(len(residues) == 25 and 0 not in residues and residues == {-a % 64 for a in p})
    check(len({(a+b) % 128 for a, b in combinations(p, 2)}) == 128)
    free = set(range(1, 64))-residues
    check(len(free) == 38 and len({sum(t) % 64 for t in combinations(free, 3)}) == 64)
    for parity in [0, 1]:
        size = {i: comb(32, i)*comb(19, 5-i) for i in (parity+2, parity+4)}
        loss = sum(v*F(3*(5-i)*128, 38*(132-4*i)) for i, v in size.items())
        lower = (sum(size.values())*(1-F(1, 14)-F(32, 122))-loss)*8
        check(lower > 4451464)
        print("Interval basis", parity, "initial units", sum(size.values()),
              "loss", loss, "minimum values", -(-lower//1))


def count():
    check(F(1, 56)+F(7, 124) <= F(16, 112) == F(1, 7))
    for parity in (1, 0):
        n = 4**5*sum(comb(32, i)*comb(16, 5-i) for i in (2+parity, 4+parity))
        lower = F(n, 128)*(1-F(1, 14)-F(32, 122))
        check(n >= 815693824 and lower > 4245917 > 2**22)
        print("Parity", parity, "choices", n, "minimum values", -(-lower//1))


def schedule(incoming, clashes):
    """Groups of new labels to add to the original row in successive checks.

    The terminal None means use the second colliding row itself. Its last
    label is still fresh even if the incoming labels have both parities.
    """
    odd = sorted(a for a in incoming if a % 2)
    even = sorted(incoming-set(odd))

    def star(group, known):
        return [{known, x} for x in group if x != known]

    if min(len(odd), len(even)) <= 1:
        big = max((odd, even), key=len)
        return star(big[:len(incoming)-1], big[0])+[None]

    o, e = set(odd) & clashes, set(even) & clashes
    if o and e:
        a, b = min(o), min(e)
        return star(odd, a)+[{a, b}]+star(even, b)[:-1]+[None]
    if o:
        a = min(o)
        return star(even, even[0])+[{a, *even[:2]}]+star(odd, a)[:-1]+[None]
    return star(odd, odd[0])+[{*odd[:2], even[0]}]+star(even, even[0])[:-1]+[None]


def verify_schedule():
    cases = 0
    for r in range(2, 6):
        for i in range(r+1):
            labels = list(range(1, 2*i, 2))+list(range(2, 2*(r-i)+1, 2))
            for mask in range(1 << r):
                clash = {x for j, x in enumerate(labels) if mask >> j & 1}
                steps = schedule(set(labels), clash)
                seen = set()
                check(len(steps) == r-1)
                for j, gain in enumerate(steps):
                    if gain is None:
                        gain = set(labels)
                    else:
                        k = len(gain & clash)
                        if len(gain) == 2:
                            check(k == 2 or sum(gain) % 2 == 0)
                        elif sum(gain) % 2 == 0:
                            check(k <= 1)
                        else:
                            check(k == 1 and any(a % 2 for a in gain & clash))
                    check(len(gain-seen) == (2 if j == 0 else 1))
                    seen |= gain
                check(seen == set(labels))
                cases += 1
    print("All parity and antipode schedules checked:", cases)


def dependent(kept):
    """Compare the naive four checks and the mixed exchange at one prime."""
    p = 65537
    z = pow(3, 256, p)
    check(pow(z, 128, p) == p-1)
    x = {a: pow(z, a, p) for a in LABELS}
    common = kept | {7}
    end = common | {8, 10, 3, 15}
    start = common | {136, 138, 131, 143}
    one = common | {8, 10, 131, 143}
    two = common | {136, 138, 3, 15}
    bridge = common | {8, 138, 3, 143}
    rows = [start, one, two, bridge, end]
    check(len({sum(row) % 256 for row in rows}) == 1)
    check(all(len(row) == 33 and plain(row) for row in rows))

    def value(row, a=None):
        v = 1
        for i in row-{a}:
            v = v*(x.get(a, -1)-x[i]) % p
        return v

    check(value(start) != value(end))

    def rank(selected):
        basis = {}
        for row in selected:
            v = [pow(value(row, a), -1, p) if a in row else 0 for a in sorted(start | end)]
            for j in range(len(v)):
                if not v[j]:
                    continue
                if j not in basis:
                    basis[j] = [i*pow(v[j], -1, p) % p for i in v]
                    break
                v = [(i-v[j]*b) % p for i, b in zip(v, basis[j])]
        return len(basis)

    check(rank([start, one, two, end]) == 3 and rank([start, one, bridge, end]) == 4)
    print("Checks at 65537: separate parity rank 3, mixed exchange rank 4")


def examples(masks, groups):
    dependent(masks[0][0])
    rng = Random(221)
    for kept, pairs, triples in masks.values():
        def moving():
            chosen = rng.sample(groups, 5)
            if sum(x % 2 for x in chosen) < 2:
                return None
            return {rng.choice(sorted(four_class(x))) for x in chosen}

        previous = {}
        for _ in range(1200):
            row = moving()
            if row is None:
                continue
            old = previous.setdefault(sum(row) % 256, row)
            if row == old:
                continue
            incoming = row-old
            clashes = {x for x in incoming if x ^ 128 in old}
            for add in schedule(incoming, clashes):
                if add is None:
                    continue
                s = sum(add) % 256
                if len(add) == 2 and add <= clashes:
                    drop = {x ^ 128 for x in add}
                elif len(add) == 2:
                    drop = pairs[s]
                elif s % 2 == 0:
                    drop = triples[s]
                else:
                    a = next(iter(add & clashes)) ^ 128
                    drop = {a} | pairs[(s-a) % 256]
                check(drop <= old | kept and len(drop) == len(add))
                new = ((old | kept)-drop) | add
                check(len(new) == 33 and new <= LABELS and sum(drop) % 256 == s)
                check(len({a % 128 for a in new}) >= 32)
    print("Sample exchanges checked for all 128 choices of padding")


if __name__ == "__main__":
    count()
    interval_basis()
    verify_schedule()
    examples(*pad())
