"""Exact certificate for the projection and shortening obstruction on the eighth-root masks."""

from collections import Counter
from itertools import combinations
from math import comb

from probe_mca_rigid_projections import occupancy, singles
from probe_padded_deep_mca import BLS, check

M = BLS // 2**128 + 1
K0 = 45080154765398123930898526594514963
ROOT = pow(7, (BLS - 1) // 256, BLS)
POWERS = tuple(pow(ROOT, j, BLS) for j in range(256))
FREE = tuple(singles(1, 3, True))
UNMARKED = (
    5,
    10,
    59,
    69,
    118,
    123,
    9,
    11,
    17,
    19,
    23,
    26,
    34,
    36,
    41,
    50,
    58,
    72,
    83,
    87,
    93,
    101,
    113,
)
MARKED = tuple(j for j in FREE if j not in UNMARKED)


def mask(a, b, flips):
    """Signed indices in one switch pattern, with 32 always negative."""
    available = singles(a, b, True)
    check(flips <= set(available), "invalid reversal")
    points = {-32} | {-j if j in flips else j for j in available}
    for t in (a, b):
        for j in (t, 128 - t, 64 - t, 64 + t):
            points.update((j, -j))
    return frozenset(i % 256 for i in points)


def phase(t):
    return (
        sum(j - 256 if j > 128 else j for j in t) % 512,
        sum(-1 if j > 128 else 1 for j in t) % 4,
    )


BASE = mask(1, 3, set())
PHASE = phase(BASE)


def repair(indices):
    """One reversal set for each available sum and parity."""
    table = {(0, 0): frozenset()}
    for j in sorted(indices):
        for (x, s), sel in list(table.items()):
            table.setdefault(((x + j) % 256, 1 - s), sel | {j})
    check(len(table) == 512, "phase repair failed")
    return table


def close_family(marks, table):
    """Grow a connected family by four flips until both signs of every free bit occur."""
    seed = table[-sum(marks) % 256, len(marks) % 2]
    used = {seed}
    queue = [seed]
    pending = set(UNMARKED)
    for f in queue:
        for edge in combinations(UNMARKED, 4):
            if sum(-x if x in f else x for x in edge) % 256:
                continue
            other = f ^ frozenset(edge)
            if other in used:
                continue
            used.add(other)
            queue.append(other)
            pending.difference_update(edge)
            if not pending:
                return [mask(1, 3, marks | bits) for bits in queue]
    raise ArithmeticError((marks, pending))


def compatible_holes(a, holes):
    """Use switches a,5 to fill two previously absent pairs."""
    allowed = set(singles(a, 5, True))
    check(set(MARKED) | holes <= allowed, "hole switch")
    table = repair(allowed - set(MARKED) - holes)
    start = phase(mask(a, 5, set()))
    dw, dp = ((v - w) // 2 for v, w in zip(start, PHASE))
    for invert in (set(), holes):
        for marks in [set(), *({j} for j in MARKED)]:
            fixed = invert | marks
            bits = table[(dw - sum(fixed)) % 256, (dp - len(fixed)) % 2]
            yield mask(a, 5, fixed | bits)


def certificate():
    check(len(MARKED) == 91, "expected 90 projections")
    check(len(set(POWERS)) == 256, "order")
    table = repair(UNMARKED)
    plain = close_family(set(), table)
    first = [t for t in plain if len(BASE - t) == 4]
    check(
        any((BASE - x) & (BASE - y) for x, y in combinations(first, 2)), "two neighbors"
    )
    chosen = set(plain)
    for d in MARKED:
        chosen.update(close_family({d}, table))
    for d, e in combinations(MARKED, 2):
        chosen.add(mask(1, 3, {d, e} | table[(-d - e) % 256, 0]))
    chosen.update(compatible_holes(1, {6, 122}))
    chosen.update(compatible_holes(3, {2, 126}))
    check({phase(t) for t in chosen} == {PHASE}, "phase")
    check(set().union(*chosen) == set(range(256)) - {0, 32, 128}, "coverage")
    values = {j: set() for j in (0, 128, 32)}
    inverses = {
        (j, i): pow((POWERS[j] - POWERS[i]) % BLS, -1, BLS)
        for j in (0, 128)
        for i in range(256)
        if i != j
    }
    for t in chosen:
        check(len(t) == 131, "size")
        for j, amplitudes in values.items():
            loc = 1
            for i in t:
                loc = loc * (POWERS[j] - POWERS[i]) % BLS
            check(loc, "excluded site")
            if j != 32:
                loc *= sum(inverses[j, i] for i in t)
            amplitudes.add(loc % BLS)
    check(all(len(s) == len(chosen) for s in values.values()), "amplitude collision")
    print(
        len(chosen),
        "certificate masks in phase",
        PHASE,
        "for",
        len(MARKED) - 1,
        "projections",
    )
    return len(chosen)


def shortening(certs):
    counts = Counter()
    for top in (0, 1):
        sub = occupancy(5, 6 - top)
        for (a, b), left in sub.items():
            for (c, d), right in sub.items():
                if a + c + top == 65:
                    counts[b + d + 1 + top] += left * right
    check(min(counts) >= 2, "two-flip bound")
    simple = sum(x * (2 ** (f - 1) // f) for f, x in counts.items())
    repeated = sum(x * (2 ** (f - 1) // comb(f, 2)) for f, x in counts.items())
    print(simple, repeated)
    for g in (2452, 2453):
        groups = 2 * (2**22 // g)
        population = min(M, groups * K0)
        check(groups * certs < population and certs < K0, "room for certificate")
        check(comb(population, 2) + (groups + 2) * population < BLS, "affine choices")
        cap = simple + (groups - 2) * repeated + 2 * K0 + len(MARKED) + 2
        print(g, groups, population, M - population, cap)
        check(10000 * cap < 431 * population, "shortening")
        check(1000000 * population > 999927 * M, "population")
        faces = 4 * K0 + len(MARKED) + 2
        b = groups - 2
        for f, x in counts.items():
            if f < 64:
                faces += x * b * 2**f
                continue
            unit = 1 + comb(f, 2)
            for t in range(4, f + 1):
                volume = 2 ** (t - 1) * (1 + f - t + comb(f - t, 2))
                labels = min(2**30, b * (2 ** (t - 1) // t))
                check(unit * labels <= b * volume, "face density")
            faces += x * (b * 2 ** (f - 1) // unit)
        check(100000 * faces < 4297 * population, "new hits allowed")
        print("With additional hits", faces)


if __name__ == "__main__":
    shortening(certificate())
