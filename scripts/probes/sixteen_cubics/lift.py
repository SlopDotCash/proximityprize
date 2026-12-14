"""Check the seven- and eight-word cubic constructions and their lifted optima.

See docs/research/proximity-gap/lifted-cubics.md. Run with python3 -B.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: lift.py")


import sys
from collections import Counter
from functools import reduce
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sixteen_septics"))
from transfer import ONE, ZERO, abs_norm, add, mul, neg, shift

# Coefficients of twice each leading scalar in ascending powers of Z.
SCALES = (
    ZERO,
    (2, 0, 0, 0, 0, 0, 0, 0),
    (1, 0, 0, 1, -1, 0, 0, -1),
    (-2, 2, 2, -2, 0, 2, -2, -2),
    (0, 2, -2, 2, 0, -2, 2, -2),
    (2, 0, 0, 1, 0, -1, 0, 0),
    (2, 0, 0, 1, 0, -1, 0, 0),
)
ROOTS = ((), (0, 1, 2), (0, 1, 3), (1, 4, 14), (1, 3, 15), (0, 4, 15), (2, 3, 14))
DEFAULT = tuple(
    frozenset(map(int, block))
    for block in [
        "0125",
        "01234",
        "016",
        "0246",
        "035",
        "2",
        "146",
        "1235",
        "2345",
        "56",
        "346",
        "136",
        "145",
        "2",
        "036",
        "045",
    ]
)
SITES = range(16)
WORDS = range(7)
Z = [shift(ONE, j) for j in SITES]
MASKS = {
    2: (0, 1),
    3: (0, 1, 3),
    4: (0, 1, 3, 4),
    5: (0, 1, 3, 5, 6),
    6: (0, 1, 3, 4, 5, 6),
    7: tuple(WORDS),
}


def diff(a, b):
    return add(a, neg(b))


def locator(roots, x):
    return reduce(mul, (diff(x, Z[j]) for j in roots), ONE)


def partition(values):
    """Collect all equality classes, including singletons."""
    rows = []
    for j in SITES:
        blocks = {}
        for i, row in enumerate(values):
            blocks.setdefault(row[j], set()).add(i)
        rows.append(list(blocks.values()))
    return rows


def witness():
    assert [abs_norm(a) for a in SCALES[1:]] == [256, 32, 256, 4096, 4, 4]
    assert len(set(ROOTS)) == 7 and all(len(set(t)) == 3 for t in ROOTS[1:])
    values = [[mul(a, locator(t, x)) for x in Z] for a, t in zip(SCALES, ROOTS)]
    rows = partition(values)
    for j, block in enumerate(DEFAULT):
        assert block in rows[j]
        assert all(c == block or len(c) == 1 for c in rows[j])
    hits = [tuple(j for j in SITES if i in DEFAULT[j]) for i in WORDS]
    assert all(len(t) == 7 for t in hits)
    profile = {
        (i, k): len(set(hits[i]).intersection(hits[k]))
        for i, k in combinations(WORDS, 2)
    }
    assert all(v == (1 if p in ((2, 6), (5, 6)) else 3) for p, v in profile.items())
    exceptions = {}
    for i, k in combinations(WORDS, 2):
        for j in SITES:
            d = diff(values[i][j], values[k][j])
            if d != ZERO:
                a = abs_norm(d)
                if a & (a - 1):
                    exceptions[i, k, j] = a
    assert exceptions == {(2, 6, 13): 64 * 7**4, (2, 6, 15): 256 * 7**4}
    print("Seven distinct cubics, 49 prescribed hits, all difference norms checked.")
    return values, hits


def evaluate(poly, x, p):
    result = 0
    for v in reversed(poly):
        result = (result * x + v) % p
    return result


def quartic_remainder(poly, c):
    """Reduce modulo 7 and Z^4 + c Z^2 + 1."""
    v = list(poly)
    while len(v) > 4:
        a = v.pop()
        v[-4] -= a
        v[-2] -= c * a
    return tuple(x % 7 for x in v) + (0,) * 4


def merged_rows(values):
    for j in (13, 15):
        d = diff(values[2][j], values[6][j])
        assert quartic_remainder(d, -3) == ZERO
        assert abs_norm(quartic_remainder(d, 3)) % 7 != 0
    rows = partition(values)
    for j in (13, 15):
        rows[j].remove({2})
        rows[j].remove({6})
        rows[j].append({2, 6})
    return rows


def screen_supports(values, hits):
    """Screen every seven-subset by its twenty-one five-row minors."""
    centre = [values[next(i for i, t in enumerate(hits) if j in t)][j] for j in SITES]
    vandermonde = {
        t: reduce(mul, (diff(Z[b], Z[a]) for a, b in combinations(t, 2)), ONE)
        for t in combinations(SITES, 4)
    }
    minors = {}
    odd = {}
    for t in combinations(SITES, 5):
        terms = [
            mul(centre[j], vandermonde[t[:i] + t[i + 1 :]]) for i, j in enumerate(t)
        ]
        d = add(*(neg(v) if i % 2 else v for i, v in enumerate(terms)))
        minors[t] = d
        n = abs_norm(d) if d != ZERO else 0
        odd[t] = n // (n & -n) if n else 0
    screen = {
        t: gcd(*(odd[r] for r in combinations(t, 5))) for t in combinations(SITES, 7)
    }
    counts = Counter(screen.values())
    assert {t for t, x in screen.items() if x == 0} == set(hits)
    print("Seven-subset gcd counts", dict(sorted(counts.items())))
    return counts, screen, minors


def centre_list(values, hits):
    counts, screen, minors = screen_supports(values, hits)
    assert counts == {0: 7, 1: 11424, 7**4: 7, 17**2: 2}
    merged = set(hits[6]) | {13}
    for t, x in screen.items():
        if x == 7**4:
            # Even if this set is feasible, it already agrees with word 6 on six sites.
            assert set(t) < merged and len(set(t).intersection(hits[6])) == 6
    roots = [z for z in range(17) if pow(z, 8, 17) == 16]
    assert len(roots) == 8
    extra = {}
    for z in roots:
        candidates = [
            t
            for t, x in screen.items()
            if x == 17**2
            and all(evaluate(minors[r], z, 17) == 0 for r in combinations(t, 5))
        ]
        if candidates:
            assert len(candidates) == 1
            extra[z] = candidates[0]
    assert extra == {
        5: (1, 2, 4, 5, 6, 10, 13),
        7: (1, 2, 4, 5, 6, 10, 13),
        10: (1, 2, 5, 10, 12, 13, 14),
        12: (1, 2, 5, 10, 12, 13, 14),
    }
    print("Centre list size 7 except size 8 in characteristic 17 at", sorted(extra))


def prices(rows, subset):
    v = [max(len(c.intersection(subset)) for c in blocks) for blocks in rows]
    return sum(v), min(v)


def check_bounds(rows, merged):
    totals = (19, 25 if merged else 24, 31, 37, 44)
    for size, m in enumerate(totals, 2):
        assert max(prices(rows, t)[0] for t in combinations(WORDS, size)) == m
    cert = (1, 2, 3, 5) if merged else (2, 5, 6)
    assert prices(rows, cert) == (7 * len(cert), 1)
    print(
        "Maximum price sums for sizes 2 to 6",
        totals,
        "and seven-word certificate",
        cert,
    )


def allocation(rows, size, s, merged):
    """For each fibre return the number of roots and the chosen class off the roots.

    A None class indicates a free fibre whose nonroot sites will be split cyclically.
    """
    selected = (2, 3, 6) if merged and size == 3 else MASKS[size]
    roots = [0] * 16
    if size == 7:
        cycle = (2, 5, 9, 10) if merged else (12, 13, 14)
        q, r = divmod(s - 1, len(cycle))
        for i, j in enumerate(cycle):
            roots[j] = q + int(i < r)
        choices = [
            next(c for c in blocks if min(DEFAULT[j]) in c)
            for j, blocks in enumerate(rows)
        ]
        assert [sum(i in c for c in choices) for i in selected] == [7] * 6 + [
            7 + int(merged)
        ]
        assert all(
            sum(i in choices[j] for j in cycle) == 1 for i in range(6 if merged else 7)
        )
    else:
        roots[5] = s - 1
        choices = []
        for blocks in rows:
            c = max((b.intersection(selected) for b in blocks), key=len)
            choices.append(c if len(c) > 1 else None)
        assert choices[5] is None
        repeated = [sum(i in c for c in choices if c) for i in selected]
        assert len(set(repeated)) == 1
        assert (repeated[0], choices.count(None)) == (
            (6, 7)
            if merged and size == 3
            else {2: (3, 13), 3: (5, 9), 4: (7, 3), 5: (7, 2), 6: (7, 2)}[size]
        )
    assert sum(roots) == s - 1 and all(0 <= x <= s for x in roots)
    hits = [s - 1] * size
    free = 0
    for j, c in enumerate(choices):
        if c is None:
            free += s - roots[j]
        else:
            for k, i in enumerate(selected):
                if i in c:
                    hits[k] += s - roots[j]
    hits = [x + (free + size - 1 - k) // size for k, x in enumerate(hits)]
    cert = selected if size < 7 else ((1, 2, 3, 5) if merged else (2, 5, 6))
    total, minimum = prices(rows, cert)
    best = (s * total + (s - 1) * (len(cert) - minimum)) // len(cert)
    formulas = {
        2: 10 * s - 1,
        3: 9 * s - 1 if merged else (26 * s - 2) // 3,
        4: (34 * s - 3) // 4,
        5: (41 * s - 4) // 5,
        6: (49 * s - 5) // 6,
        7: (31 * s - 3) // 4 if merged else (23 * s - 2) // 3,
    }
    assert min(hits) == best == formulas[size]
    return selected, roots, choices, best


def physical_test(rows, eight):
    """Evaluate the lifted words and one centre on every site, including nondyadic lengths."""
    p = 12289
    assert all(p % a for a in range(2, isqrt(p) + 1))
    for s in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64):
        n = 16 * s
        g = pow(11, (p - 1) // n, p)
        z = pow(g, s, p)
        assert len({pow(g, i, p) for i in range(n)}) == n and pow(g, n, p) == 1
        fibres = [[pow(g, j + 16 * t, p) for t in range(s)] for j in SITES]
        scales = [evaluate(a, z, p) for a in SCALES]
        for size in range(2, 8):
            selected, roots, choices, best = allocation(rows, size, s, False)
            zeros = [x for j in SITES for x in fibres[j][: roots[j]]]
            words = [[] for _ in selected]
            matches = [0] * size
            cursor = 0
            for j in SITES:
                for t, x in enumerate(fibres[j]):
                    h = prod((x - a) % p for a in zeros) % p
                    assert (h == 0) == (t < roots[j])
                    y = pow(x, s, p)
                    vals = [
                        h
                        * scales[i]
                        * prod((y - pow(z, r, p)) % p for r in ROOTS[i])
                        % p
                        for i in WORDS
                    ]
                    if h == 0:
                        centre = 0
                    elif choices[j] is None:
                        centre = vals[selected[cursor % size]]
                        cursor += 1
                    else:
                        centre = vals[min(choices[j])]
                    for k, i in enumerate(selected):
                        words[k].append(vals[i])
                        matches[k] += int(vals[i] == centre)
            assert min(matches) == best and len(set(map(tuple, words))) == size
        for size in (7, 8):
            selected, roots, changes, best = eight_allocation(
                partition(eight), None, s, size
            )
            zeros = [x for j in SITES for x in fibres[j][: roots[j]]]
            word = {i: [] for i in selected}
            matches = Counter()
            for j in SITES:
                vals = [evaluate(row[j], z, p) for row in eight]
                owner = next(i for i, t in enumerate(HITS8) if j in t)
                moved, other = changes.get(j, (0, owner))
                for t, x in enumerate(fibres[j]):
                    assert pow(x, s, p) == pow(z, j, p)
                    h = prod((x - a) % p for a in zeros) % p
                    assert (h == 0) == (t < roots[j])
                    centre = h * vals[other if t < roots[j] + moved else owner] % p
                    for i in selected:
                        word[i].append(h * vals[i] % p)
                        matches[i] += int(word[i][-1] == centre)
            assert len(set(map(tuple, word.values()))) == size
            assert min(matches.values()) == best
    print("All lift sizes evaluated on 12 domains through length 1024 over F_12289.")


# The new eight-word example uses integral scalars without any rescaling.
HITS8 = (
    (0, 1, 2, 7, 8, 10, 13),
    (0, 1, 3, 5, 6, 8, 14),
    (0, 2, 3, 4, 6, 7, 15),
    (0, 4, 5, 8, 11, 12, 13),
    (1, 2, 6, 9, 10, 11, 14),
    (2, 3, 4, 9, 10, 12, 13),
    (3, 7, 8, 10, 12, 14, 15),
    (4, 5, 6, 9, 12, 14, 15),
)
CYCLE = (1, 15, 3, 11, 13, 5, 7, 9)


def eight_values():
    two = add(ONE, ONE)
    u = add(Z[1], Z[3], neg(Z[5]), neg(Z[7]))
    assert mul(diff(mul(u, u), add(two, two)), diff(mul(u, u), add(two, two))) == add(
        *([ONE] * 8)
    )
    bases = [
        (ZERO, ()),
        (two, (0, 1, 8)),
        (add(two, u), (0, 2, 7)),
        (add(ONE, Z[4]), (0, 8, 13)),
        (diff(ONE, Z[4]), (1, 2, 10)),
        (two, (2, 10, 13)),
        (diff(two, u), (7, 8, 10)),
    ]
    values = [[mul(a, locator(t, x)) for x in Z] for a, t in bases]
    values.append(
        [diff(values[1][j], mul(two, locator((5, 6, 14), Z[j]))) for j in SITES]
    )
    assert len({t for _, t in bases}) == 7
    for a, t in bases[1:]:
        norm = abs_norm(a)
        assert norm & (norm - 1) == 0 and len(set(t)) == 3
    for j, blocks in enumerate(partition(values)):
        default = {i for i, t in enumerate(HITS8) if j in t}
        assert default in blocks
        assert all(
            len(c) == 1 or c == default or (j == 11 and c == {0, 7}) for c in blocks
        )
    assert values[7][0] != ZERO and values[7][11] == ZERO
    odd_primes = set()
    for i, k in combinations(range(8), 2):
        for j in SITES:
            v = diff(values[i][j], values[k][j])
            if v != ZERO:
                n = abs_norm(v)
                odd_primes.add(n // (n & -n))
    assert odd_primes == {1, 17**2}
    counts, screen, _ = screen_supports(values, HITS8)
    assert counts == {0: 8, 1: 11418, 17**2: 14}
    assert all(
        max(len(set(t).intersection(h)) for h in HITS8) == 6
        for t, g in screen.items()
        if g == 17**2
    )
    print("Second centre list size 8 in every admissible field.")
    return values


def dual_prices(rows, coeff):
    w = tuple(map(int, coeff))
    m = [max(sum(w[i] for i in c) for c in blocks) for blocks in rows]
    assert sum(m) == 7 * sum(w)
    return sum(w), min(m)


def eight_bounds(rows, z):
    # Digits give weights in index order. A zero at the omitted index certifies the subset.
    if z in (5, 7):
        certs = ("01011120", "10011101", "11002111", "11011011", "11020111")
    elif z in (10, 12):
        certs = ("00111000", "10011101", "11102101", "11120101")
    else:
        certs = ("00122010", "10011111", "10111101", "22104212", "22140212")
    assert all(any(v[i] == "0" for v in certs) for i in range(8))
    for v in certs:
        w, m = dual_prices(rows, v)
        assert 5 * m >= w if z in (5, 7, 10, 12) else 7 * m >= 2 * w
    full = "21033142" if z in (3, 5, 6, 7) else "21433102"
    assert dual_prices(rows, full) == (16, 6)


def eight_allocation(rows, z, s, size):
    selected = set(range(8))
    roots = Counter()
    changes = {}

    def cycle(reps, sites):
        q, r = divmod(reps, len(sites))
        for i, j in enumerate(sites):
            roots[j] += q + int(i < r)

    if size == 8:
        cycle(s - 1, CYCLE)
        best = (61 * s - 5) // 8
    elif z in (5, 7, 10, 12):
        selected.remove(6 if z in (5, 7) else 2)
        q, r = divmod(s - 1, 5)
        roots.update({3: q, 7: 2 * q, 15: 2 * q})
        cycle(r, (3, 7, 15, 11))
        changes = {11: (q, 0)}
        best = (39 * s - 4) // 5
    else:
        selected.remove(4)
        q, r = divmod(s - 1, 7)
        roots.update({11: 6 * q, 9: q})
        cycle(r, (1, 9, 11))
        changes = {1: (2 * q, 3), 7: (q, 3), 9: (q, 3), 15: (q, 3), 11: (q, 0)}
        best = (54 * s - 5) // 7
    assert sum(roots.values()) == s - 1
    hits = [s - 1] * 8
    for j, blocks in enumerate(rows):
        owner = next(i for i, t in enumerate(HITS8) if j in t)
        moved, other = changes.get(j, (0, owner))
        assert 0 <= moved <= s - roots[j]
        for count, i in ((moved, other), (s - roots[j] - moved, owner)):
            for k in next(c for c in blocks if i in c):
                hits[k] += count
    assert min(hits[i] for i in selected) == best
    return selected, roots, changes, best


def check_eight():
    values = eight_values()
    for r in range(1, 9):
        assert (
            max(len(set(t).intersection(CYCLE[:r])) for t in HITS8) == (3 * r + 7) // 8
        )
    for z in [None] + [t for t in range(17) if pow(t, 8, 17) == 16]:
        rows = partition(
            values
            if z is None
            else [[evaluate(a, z, 17) for a in row] for row in values]
        )
        eight_bounds(rows, z)
        for s in (*range(1, 113), 2**26):
            for size in (7, 8):
                eight_allocation(rows, z, s, size)
    print("Seven- and eight-word cycles and all characteristic-17 exceptions checked.")
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    values, hits = witness()
    centre_list(values, hits)
    ordinary = partition(values)
    for merged, rows in ((False, ordinary), (True, merged_rows(values))):
        check_bounds(rows, merged)
        for s in (*range(1, 1001), 2**26):
            for size in range(2, 8):
                allocation(rows, size, s, merged)
    physical_test(ordinary, check_eight())
