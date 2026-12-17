#!/usr/bin/env python3
"""Exact local incidence exclusions for ten and nine sites on a smooth order-32 grid.

Standard library only. No imported repository code; no disabled assertions.
Enumerates fixed-leave triangle decompositions, checks coordinate identities,
and exhausts the characteristic-five projection exception in F_5[X]/(X^8-2).
"""

import argparse
from array import array
from collections import Counter
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


NINE = (
    (0, 5, 6),
    (0, 7, 8),
    (1, 3, 5),
    (1, 4, 7),
    (1, 6, 8),
    (2, 3, 8),
    (2, 4, 6),
    (2, 5, 7),
    (3, 6, 7),
    (4, 5, 8),
)
TEN_A = (
    (0, 4, 6),
    (0, 5, 8),
    (0, 7, 9),
    (1, 2, 3),
    (1, 4, 7),
    (1, 5, 9),
    (1, 6, 8),
    (2, 4, 8),
    (2, 5, 7),
    (2, 6, 9),
    (3, 4, 9),
    (3, 5, 6),
    (3, 7, 8),
)
TEN_B = (
    (0, 4, 6),
    (0, 5, 8),
    (0, 7, 9),
    (1, 2, 4),
    (1, 3, 7),
    (1, 5, 9),
    (1, 6, 8),
    (2, 3, 8),
    (2, 5, 7),
    (2, 6, 9),
    (3, 4, 9),
    (3, 5, 6),
    (4, 7, 8),
)
HESSE_EIGHT = (
    (0, 1, 2),
    (0, 3, 6),
    (0, 4, 7),
    (1, 3, 8),
    (1, 4, 6),
    (2, 3, 7),
    (2, 4, 8),
    (6, 7, 8),
)
FIVE_POINTS = (
    (2, 4, 1),
    (1, 0, 0),
    (0, 1, 0),
    (1, 0, 1),
    (1, 1, 0),
    (0, 1, 2),
    (4, 1, 1),
    (0, 0, 1),
    (1, 1, 1),
    (3, 1, 2),
)


def decompositions(n, leave):
    pairs = list(combinations(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    triples = [
        t
        for t in combinations(range(n), 3)
        if not any(p in leave for p in combinations(t, 2))
    ]
    masks = [sum(1 << index[p] for p in combinations(t, 2)) for t in triples]
    choices = [
        [j for j, m in enumerate(masks) if m >> i & 1] for i in range(len(pairs))
    ]
    solutions = set()

    def search(left, chosen):
        if not left:
            sol = tuple(sorted(triples[j] for j in chosen))
            require(sol not in solutions, "duplicate exact-cover leaf")
            solutions.add(sol)
            return
        bits, best = left, None
        while bits:
            bit = bits & -bits
            bits -= bit
            opts = [
                j for j in choices[bit.bit_length() - 1] if masks[j] & left == masks[j]
            ]
            if not opts:
                return
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) == 1:
                break
        for j in best:
            search(left ^ masks[j], chosen + [j])

    search(sum(1 << index[p] for p in pairs if p not in leave), [])
    return solutions


def leave_automorphisms(n, leave):
    degrees = Counter(v for pair in leave for v in pair)
    parts = [
        [v for v in range(n) if degrees[v] == d]
        for d in sorted({degrees[v] for v in range(n)})
    ]
    for pp in product(*(list(permutations(part)) for part in parts)):
        image = dict(zip(sum(parts, []), sum((list(p) for p in pp), [])))
        if {tuple(sorted((image[a], image[b]))) for a, b in leave} == leave:
            yield tuple(image[i] for i in range(n))


def classification():
    cases = [
        (9, {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)}, [NINE], 24, 192, [24]),
        (
            10,
            {(0, 1), (0, 2), (0, 3), (4, 5), (6, 7), (8, 9)},
            [TEN_A, TEN_B],
            144,
            288,
            [48, 96],
        ),
    ]
    for n, leave, reps, count, acount, osizes in cases:
        sols = decompositions(n, leave)
        autos = list(leave_automorphisms(n, leave))
        require(len(sols) == count and len(autos) == acount, "classification counts")
        covered = set()
        for rep, expected in zip(reps, osizes):
            orbit = {
                tuple(sorted(tuple(sorted(mp[v] for v in t)) for t in rep))
                for mp in autos
            }
            require(len(orbit) == expected, "orbit size")
            require(not covered & orbit, "orbits overlap")
            covered |= orbit
        require(covered == sols, "classification is not exhaustive")
        print(
            f"{n} sites: {count} decompositions; {len(reps)} classes; orbits {osizes}"
        )
    image = {0: 1, 1: 3, 2: 5, 3: 8, 4: 7, 6: 6, 7: 4, 8: 2}
    require(
        {tuple(sorted(image[v] for v in t)) for t in HESSE_EIGHT}
        == {t for t in NINE if 0 not in t},
        "eight-site Hesse embedding",
    )
    print("Nine-site class minus site 0 is exactly the eight-site Hesse pattern.")
    missing = {(0, 1, 2), (0, 3, 4)}
    require(not missing & set(NINE), "forced triples already present")


# Integer polynomial arithmetic, coefficients in increasing degree.
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a)


def addp(a, b):
    return trim(
        [
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ]
    )


def negp(a):
    return tuple(-x for x in a)


def subp(a, b):
    return addp(a, negp(b))


def mulp(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def determinant(a, b, c):
    return addp(
        subp(
            mulp(a[0], subp(mulp(b[1], c[2]), mulp(b[2], c[1]))),
            mulp(a[1], subp(mulp(b[0], c[2]), mulp(b[2], c[0]))),
        ),
        mulp(a[2], subp(mulp(b[0], c[1]), mulp(b[1], c[0]))),
    )


def constant_point(*v):
    return tuple((x,) for x in v)


def hesse_completion_certificate():
    # Hesse labels; the nine-site class has Hesse point 5 on lines 256 and 345.
    P = {
        0: constant_point(1, 0, 0),
        1: constant_point(0, 1, 0),
        6: constant_point(0, 0, 1),
        3: constant_point(1, 0, 1),
        4: constant_point(0, 1, 1),
        7: ((0, 1), (1,), (1,)),
        8: ((1,), (1, -1), (1,)),
        2: ((0, 1), (1, -1), (0,)),
        5: ((0, 1), (1, -1), (1,)),
    }
    h = (1, -1, 1)
    for triple in HESSE_EIGHT:
        require(
            determinant(*(P[i] for i in triple)) in ((0,), h, negp(h)),
            "Hesse eight coordinate identity",
        )
    for triple in ((2, 5, 6), (3, 4, 5), (0, 5, 8), (1, 5, 7)):
        require(
            determinant(*(P[i] for i in triple)) == (0,), "Hesse completion identity"
        )
    image = {0: 1, 1: 3, 2: 5, 3: 8, 4: 7, 5: 0, 6: 6, 7: 4, 8: 2}
    require(
        {tuple(sorted(image[v] for v in t)) for t in ((0, 5, 8), (1, 5, 7))}
        == {(0, 1, 2), (0, 3, 4)},
        "forced extra lines in N",
    )
    print(
        "Nine-site closure forces extra triples 012 and 034: profile impossible over every field."
    )


def coordinate_certificates():
    A = {
        1: constant_point(1, 0, 0),
        2: constant_point(0, 1, 0),
        3: constant_point(1, 1, 0),
        4: ((1, -1), (0, -1), (1,)),
        5: constant_point(0, 0, 1),
        6: constant_point(1, 1, 1),
        7: ((0,), (0, -1), (1,)),
        8: ((1, -1), (1,), (1,)),
        9: constant_point(1, 0, 1),
    }
    for t in TEN_A:
        if 0 not in t:
            expected = (0, -2) if t == (3, 7, 8) else (0,)
            require(determinant(*(A[i] for i in t)) == expected, "type A identity")
    B = {
        0: ((1, 0, -1), (1, 1, -1), (1,)),
        1: constant_point(1, 0, 0),
        2: constant_point(0, 1, 0),
        3: constant_point(1, 0, 1),
        4: constant_point(1, 1, 0),
        5: ((0,), (1,), (0, 1)),
        6: ((1, -1), (1,), (1,)),
        7: constant_point(0, 0, 1),
        8: constant_point(1, 1, 1),
        9: ((0, 1, -1), (1,), (0, 1)),
    }
    h, f = (1, 0, 1), (1, -1, -1, 2, -1)
    for t in TEN_B:
        expected = h if t == (3, 4, 9) else negp(f) if t == (0, 7, 9) else (0,)
        require(determinant(*(B[i] for i in t)) == expected, f"type B identity {t}")
    require(subp(f, mulp((0, 2, -1), h)) == (1, -3), "linear remainder")
    require(subp(mulp((9,), h), mulp((-1, 3), (1, 3))) == (10,), "constant obstruction")
    # Characteristic-five normal form has exactly the claimed collinear triples.
    pts = [tuple((x,) for x in p) for p in FIVE_POINTS]
    actual = {
        t
        for t in combinations(range(10), 3)
        if determinant(*(pts[i] for i in t))[0] % 5 == 0
    }
    require(actual == set(TEN_B), "F5 positive control has extra/missing triples")
    normalized = set()
    for p in FIVE_POINTS:
        u = next(x for x in p if x % 5)
        normalized.add(tuple(x * pow(u, -1, 5) % 5 for x in p))
    require(len(normalized) == 10, "F5 points are not distinct")
    print("Coordinate identities: type A forces 2t=0 (t nonzero); type B forces 10=0.")
    print(
        "Characteristic 5: unique type B normal form, exactly 13 triples, no four collinear."
    )


def neighboring_profiles():
    # Eleven triples leave one triangle. Removing a line meeting it once
    # gives the already classified bowtie leave, which forces both missing lines.
    leave = {(0, 1), (0, 2), (1, 2)}
    systems = decompositions(9, leave)
    require(len(systems) == 120, "eleven-triple fixed-leave count")
    bowtie = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)}
    ten_systems = decompositions(9, bowtie)
    L = {0, 1, 2}
    for system in systems:
        M = next((set(t) for t in system if len(set(t) & L) == 1), None)
        require(M is not None, "no transversal line through unused triangle")
        v = next(iter(M & L))
        order = (
            [v] + sorted(L - {v}) + sorted(M - {v}) + sorted(set(range(9)) - (L | M))
        )
        image = {old: new for new, old in enumerate(order)}
        reduced = tuple(
            sorted(tuple(sorted(image[i] for i in t)) for t in system if set(t) != M)
        )
        require(reduced in ten_systems, "eleven-triple deletion does not give N")
    print("All 120 eleven-triple systems force the missing twelfth triple.")
    # Rational positive controls: sharp geometric E=36 and E=49 moment bounds.
    points = (
        (1, 0, 0),
        (0, 1, 0),
        (-1, 1, -3),
        (0, 0, 1),
        (1, 1, 1),
        (-1, 2, -2),
        (1, 0, 2),
        (0, 1, 1),
        (-1, 1, -1),
        (1, 1, 0),
    )
    for n, a, E, profile in [
        (9, 10, 36, [3] * 6 + [4] * 3),
        (10, 12, 49, [2] + [3] * 2 + [4] * 7),
    ]:
        pts = [constant_point(*p) for p in points[:n]]
        triples = [
            t
            for t in combinations(range(n), 3)
            if determinant(*(pts[i] for i in t)) == (0,)
        ]
        deg = [sum(i in t for t in triples) for i in range(n)]
        require(
            len(triples) == a and sorted(deg) == profile, "rational control profile"
        )
        require(sum(d * (d - 1) // 2 for d in deg) == E, "rational control moment")
        require(
            all(
                sum(set(pair) <= set(t) for t in triples) <= 1
                for pair in combinations(range(n), 2)
            ),
            "four collinear in control",
        )
    print(
        "Rational controls attain E=36 at nine sites/ten triples and E=49 at ten/twelve."
    )


class Field5Eight:
    """Quotient arithmetic in F5[z]/(z^8-2), encoded in base 5.

    The full nonzero cycle of z+z^2 certifies that this quotient is a field.
    Log tables are generated, not loaded or assumed.
    """

    size = 390625
    half = 625

    def __init__(self):
        digits = [tuple((a // 5**i) % 5 for i in range(4)) for a in range(625)]
        self.ad = array(
            "H",
            (
                sum(((x + y) % 5) * 5**i for i, (x, y) in enumerate(zip(a, b)))
                for a in digits
                for b in digits
            ),
        )
        self.ng = [sum((-x % 5) * 5**i for i, x in enumerate(a)) for a in digits]
        self.exp = array("I")
        self.log = array("i", [-1]) * self.size
        a = 1
        while self.log[a] < 0:
            require(a != 0, "generator reached zero")
            self.log[a] = len(self.exp)
            self.exp.append(a)
            a = self.shift(self.add(a, self.shift(a)))
        require(a == 1 and len(self.exp) == self.size - 1, "full field cycle failed")
        require(self.log[0] == -1, "zero in multiplicative cycle")

    def add(self, a, b):
        return (
            self.ad[(a % 625) * 625 + b % 625]
            + 625 * self.ad[(a // 625) * 625 + b // 625]
        )

    def neg(self, a):
        return self.ng[a % 625] + 625 * self.ng[a // 625]

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    @staticmethod
    def shift(a):
        return (a % 78125) * 5 + (2 * (a // 78125)) % 5

    def slow_mul(self, a, b):
        r = 0
        for _ in range(8):
            for _ in range(b % 5):
                r = self.add(r, a)
            a, b = self.shift(a), b // 5
        return r

    def mul(self, a, b):
        return self.exp[(self.log[a] + self.log[b]) % (self.size - 1)] if a and b else 0

    def div(self, a, b):
        require(b != 0, "division by zero")
        return self.exp[(self.log[a] - self.log[b]) % (self.size - 1)] if a else 0


def characteristic_five_census():
    F = Field5Eight()
    roots = [1]
    for _ in range(31):
        roots.append(F.shift(roots[-1]))
    require(
        len(set(roots)) == 32 and roots[16] == 4 and F.shift(roots[-1]) == 1,
        "primitive root order",
    )
    ids = {a: i for i, a in enumerate(roots)}
    root_logs = {F.log[a]: i for i, a in enumerate(roots)}
    for a in roots:
        for b in roots:
            require(F.slow_mul(a, b) == F.mul(a, b), "root product cross-check")

    def projected(n, d):
        if n == 0 or d == 0:
            return None
        return root_logs.get((F.log[n] - F.log[d]) % (F.size - 1))

    # Images P1=1, P2=b, P7=c, P4=d, P3=e fix the numerator and denominator.
    coeff = {}
    for b in roots[1:]:
        for d in roots[1:]:
            if b == d:
                continue
            g = F.div(F.sub(1, d), F.sub(d, b))
            gb = F.mul(g, b)
            require(F.slow_mul(g, F.sub(d, b)) == F.sub(1, d), "ratio cross-check")
            require(F.slow_mul(g, b) == gb, "coefficient cross-check")
            coeff[b, d] = g, gb
    counts = [0] * 6
    first_eight = None
    extra = (8, 5, 6, 0, 9)
    for b in roots[1:]:
        for d in roots[1:]:
            if d == b:
                continue
            g, gb = coeff[b, d]
            for c in roots[1:]:
                if c == b or c == d:
                    continue
                for e in roots[1:]:
                    if e in (b, c, d):
                        continue
                    counts[0] += 1
                    h, hc = coeff[c, e]
                    seen = {0, ids[b], ids[c], ids[d], ids[e]}
                    values = []
                    for level, site in enumerate(extra, 1):
                        r, s, t = FIVE_POINTS[site]
                        num = F.add(r, F.add(F.mul(s, gb), F.mul(t, hc)))
                        den = F.add(r, F.add(F.mul(s, g), F.mul(t, h)))
                        z = projected(num, den)
                        if z is None or z in seen:
                            break
                        seen.add(z)
                        values.append(z)
                        counts[level] += 1
                        if level == 3 and first_eight is None:
                            first_eight = [0, ids[b], ids[c], ids[d], ids[e]] + values
    require(counts == [755160, 35280, 112, 28, 0, 0], f"projection census {counts}")
    print("F5^8 exhaustive projection counts, testing sites [8,5,6,0,9]:", counts)
    require(first_eight == [0, 1, 12, 22, 6, 11, 17, 27], "positive frame")
    print("Eight-site positive control (site order [1,2,7,4,3,8,5,6]):", first_eight)
    print("No injective projection of the characteristic-five exception onto mu_32.")


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    classification()
    coordinate_certificates()
    hesse_completion_certificate()
    neighboring_profiles()
    characteristic_five_census()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
