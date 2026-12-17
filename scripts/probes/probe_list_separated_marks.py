"""Certificates for the one-site extension at eighth rate.

All selector construction and propagation computations use exponents in the
cyclic group of order 256. No numeric linear algebra or large field choice
is needed for the rank and counting checks.
"""

from itertools import product
from math import comb

LABELS = set(range(256)) - {0, 128}
H = 2**22
CHORD = 2748060743418748785683452687


def check(ok):
    if not ok:
        raise AssertionError("selector check failed")


def plain(labels):
    return len({x % 128 for x in labels}) == len(labels)


def pair(available, total):
    for a in sorted(available):
        b = (total-a) % 256
        if b in available and a % 128 != b % 128:
            return {a, b}
    raise AssertionError("missing complementary pair")


def extendable(known, base):
    return known - base - {x ^ 128 for x in base}


def initial():
    a = range(1, 7)
    b = range(7, 38, 6)
    c = [(38+36*i) % 256 for i in range(8)]
    triples = {sum(t) % 256: set(t) for t in product(a, b, c)}
    core = set(a) | set(b) | set(c)
    check(len(triples) == 256 and len(core) == 20 and plain(core) and core <= LABELS)
    core.update(sorted(extendable(LABELS, core) & set(range(2, 128, 2)))[:11])
    check(len(core) == 31 and plain(core))
    return core, triples


def certificate(target, core, triples):
    total = (target-sum(core)) % 256
    first = core | pair(extendable(LABELS, core), total)
    second = core | pair(extendable(LABELS, first), total)
    seed = first | second
    check(len(seed) == 35 and plain(seed) and len(first & second) == 31)
    rows = [first, second]
    known = set(seed)
    for x in sorted(extendable(LABELS, seed)):
        drop = triples[(sum(seed)+x-target) % 256]
        rows.append((seed-drop) | {x})
        known.add(x)
    check(len(known) == 219)
    for x in sorted(LABELS-known):
        fixed = {x}
        for a in sorted(known, key=lambda z: (z % 2, z)):
            if (a ^ 128) not in fixed:
                fixed.add(a)
                if len(fixed) == 31:
                    break
        possible = extendable(known, fixed)
        check(len(possible) >= 157)
        rows.append(fixed | pair(possible, target-sum(fixed)))
        known.add(x)

    # Starting with 33 free labels, each check must add exactly one new label.
    marked = set(seed)
    for row in (first, second):
        marked.remove(min(row-core))
    check(len(marked) == 33)
    for row in rows:
        check(row <= LABELS and len(row) == 33 and plain(row))
        check(sum(row) % 256 == target and len(row-marked) == 1)
        marked.update(row)
    check(marked == LABELS and len(rows) == 221)
    return rows


def main():
    total = comb(127, 33)*2**33 + comb(127, 31)*2**31*96
    size = (total+255)//256
    check(size == 404584611285165081740116449562302873600 > 2**128)
    check(H*CHORD < size)
    check(2*18893 < H-2)
    colours = H-comb(33, 2)*111
    check(1000*comb(90, 2) < colours)
    print("Lower bound for the largest product class:", size)
    print("Query capacity from the uniform anchor bound:", H*CHORD)
    print("Available colours per greedy step:", colours)
    core, triples = initial()
    for target in range(256):
        certificate(target, core, triples)
    print("256 product classes, 221 independent checks for each class")


if __name__ == "__main__":
    main()
