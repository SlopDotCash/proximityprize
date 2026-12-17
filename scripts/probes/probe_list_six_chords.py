"""Small independent checks for the six free labels and the distinct basis.

All arithmetic is integral or rational. Exponents are taken modulo 256.
"""

from fractions import Fraction as F
from math import comb

from probe_list_separated_marks import LABELS, check, plain


def independence():
    """The mod-three logarithm test on all 64 odd inverse classes."""
    q, z = 15361, 5332
    check(all(q % p for p in range(2, 124)))
    check(pow(z, 128, q) == q-1)
    logs = {pow(7, i, q): i % 3 for i in range(q-1)}
    check(len(logs) == q-1)
    odd = range(1, 128, 2)
    rows = [[logs[(2+pow(z, i*j, q)+pow(z, -i*j, q)) % q] for j in odd]
            for i in odd]
    for j in range(64):
        pivot = next(i for i in range(j, 64) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x*rows[j][j] % 3 for x in rows[j]]
        for i in range(j+1, 64):
            c = rows[i][j]
            rows[i] = [(x-c*y) % 3 for x, y in zip(rows[i], rows[j])]
    check(all(row[i] == 1 and not any(row[:i]) for i, row in enumerate(rows)))
    print("Odd chord independence, rank 64 over F3")


def four_class(a):
    return {a % 256, (-a) % 256, (128+a) % 256, (128-a) % 256}


def calculate():
    values = set(range(1, 256, 2)) - four_class(1)
    check(len(values) == 124 and len({min(four_class(a)) for a in values}) == 31)
    choices = comb(31, 6) * 4**6
    collisions = F(comb(6, 4)+1, 4*(31-5))
    check(collisions == F(2, 13))
    floor = choices * (1 - collisions/2 - F(64, 122)) / 128
    check(floor == F(572713344, 61) and int(floor) >= 2**23)
    print("Choices:", choices, "distinct values forced:", int(floor)+1)
    even = sorted(i for i in LABELS if i % 2 == 0)
    for total in range(256):
        filler = set(even[:25-total % 2])
        if total % 2:
            filler.add(1)
        pairs = {(a, (total-sum(filler)-a) % 256) for a in even}
        good = [filler | {a, b} for a, b in pairs
                if b in LABELS and len(filler | {a, b}) == 27 and plain(filler | {a, b})]
        check(good and all(sum(row) % 256 == total and not row & values for row in good))
    print("All 256 padding sums passed")


def core_for(target):
    """Give the sum correction first to the largest member of each interval."""
    entries = list(range(3, 18)) + list(range(-23, -8))
    delta = (target-189-sum(entries)) % 128
    for start, width in [(0, 5), (15, 4)]:
        for i in reversed(range(start, start+15)):
            shift = min(width, delta)
            entries[i] += shift
            delta -= shift
    check(delta == 0)
    if (sum(entries)+189-target) % 256:
        entries[0] += 128
    core = {a % 256 for a in entries}
    check(len(core) == 30 and plain(core) and core <= LABELS)
    check((sum(core)+189) % 256 == target)
    return core


def triples(total):
    """Enumerate all legal triples and verify distinct reduced complex lifts."""
    records = set()
    result = []
    for a in sorted(LABELS):
        for b in range(a+1, 256):
            c = (total-a-b) % 256
            row = {a, b, c}
            if not (b < c and row <= LABELS and plain(row)):
                continue
            middle = row | {(total-x) % 256 for x in row}
            check(len(middle) == 6 and plain(middle))
            key = tuple(sorted((x % 128, 1 if x < 128 else -1) for x in middle))
            check(key not in records)
            records.add(key)
            result.append(row)
    return result


def centred_rows(rest):
    def shift(a):
        return (63+a) % 256

    seeds = {shift(a) for a in (0, 1, 2)}
    check(seeds <= rest)
    rows = [(-1, 0, 1), (-2, 0, 2), (-3, 1, 2), (3, 0, -3)]
    for n in range(4, 129):
        a = 1 if n <= 40 else 40 if n <= 79 else 67 if n <= 107 else 91
        for sign in ([1, -1] if n < 128 else [1]):
            if shift(sign*n) in rest:
                rows.append((sign*n, -sign*a, sign*(a-n)))
    checks = [{shift(a) for a in row} for row in rows]
    check(len(checks) == 191 and len(checks[0] & checks[1]) == 1)
    return seeds, checks


def test_triples():
    from probe_list_uniform_anchor import BLS
    from math import prod

    # A single field replay illustrates the greedy choice of orientations.
    # The general proof uses the norm estimate instead of this evaluation.
    eta = pow(7, (BLS-1)//256, BLS)
    check(pow(eta, 128, BLS) == BLS-1 and 244**32 < 2**254)
    factors = {a: (-1-pow(eta, a, BLS)) % BLS for a in LABELS}

    def prediction(row):
        return prod(factors[x] for x in row) % BLS

    change = triples(61)
    ordinary = triples(189)
    for rows in (ordinary, change):
        check(len({prediction(row) for row in rows}) == len(rows))
    print("Triple classes at sums 189 and 61:", len(ordinary), len(change))
    smallest = len(change)
    for target in range(256):
        core = core_for(target)
        rest = LABELS-core-{a ^ 128 for a in core}
        check(len(rest) == 194)
        seeds, centred = centred_rows(rest)
        known = seeds | core
        used = set()

        def append(row):
            value = prediction(row)
            check(len(row) == 33 and row <= LABELS and plain(row))
            check(sum(row) % 256 == target and len(row-known) == 1)
            check(value != 0 and value not in used)
            used.add(value)
            known.update(row)

        for row in centred:
            check(row <= rest)
            append(core | row)
        check(known == rest | core)
        choices = [row for row in change if row <= rest]
        smallest = min(smallest, len(choices))
        check(6*len(choices) >= 194*(194-62-2-2-4) > 6*221)
        for a in sorted(core):
            flip = (core-{a}) | {a ^ 128}
            candidate = next(row for row in choices if prediction(row | flip) not in used)
            append(flip | candidate)
        check(known == LABELS and len(used) == 221)
    print("Every product has 221 independent checks with distinct predictions at BLS")
    print("Fewest available triples for a changed orientation:", smallest)


if __name__ == "__main__":
    independence()
    calculate()
    test_triples()
