#!/usr/bin/env python3
"""Exact independent checks of the 14-site four-line obstruction.

No packages, probabilistic tests, assertion statements, or numerical tolerances.
The projective argument is in affine-four-directions.md.
"""

import argparse
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Field:
    def __init__(self, p, modulus):
        self.p, self.modulus = p, tuple(modulus)
        self.degree = len(modulus)
        self.q = p**self.degree
        self.digits = [
            tuple((x // (p**i)) % p for i in range(self.degree)) for x in range(self.q)
        ]
        self.add_table = [
            [
                self.encode(
                    [(a + b) % p for a, b in zip(self.digits[x], self.digits[y])]
                )
                for y in range(self.q)
            ]
            for x in range(self.q)
        ]
        self.mul_table = [
            [self._mul(x, y) for y in range(self.q)] for x in range(self.q)
        ]
        self.inv_table = [0] * self.q
        for x in range(1, self.q):
            inverse = [y for y in range(1, self.q) if self.mul(x, y) == 1]
            require(
                len(inverse) == 1, f"modulus does not define field: {p}, {modulus}, {x}"
            )
            self.inv_table[x] = inverse[0]

    def encode(self, ds):
        return sum(a * self.p**i for i, a in enumerate(ds))

    def _mul(self, x, y):
        ds = [0] * (2 * self.degree - 1)
        for i, a in enumerate(self.digits[x]):
            for j, b in enumerate(self.digits[y]):
                ds[i + j] = (ds[i + j] + a * b) % self.p
        for k in range(len(ds) - 1, self.degree - 1, -1):
            c = ds[k]
            for j, b in enumerate(self.modulus):
                ds[k - self.degree + j] = (ds[k - self.degree + j] - c * b) % self.p
        return self.encode(ds[: self.degree])

    def add(self, a, b):
        return self.add_table[a][b]

    def mul(self, a, b):
        return self.mul_table[a][b]

    def neg(self, a):
        return self.encode([(-d) % self.p for d in self.digits[a]])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def dot(self, a, b):
        v = 0
        for x, y in zip(a, b):
            v = self.add(v, self.mul(x, y))
        return v

    def normalize(self, xs):
        a = next((x for x in xs if x), None)
        require(a is not None, "zero homogeneous point")
        return tuple(self.mul(x, self.inv_table[a]) for x in xs)


def projective_points(f):
    return (
        [(1, a, b) for a in range(f.q) for b in range(f.q)]
        + [(0, 1, a) for a in range(f.q)]
        + [(0, 0, 1)]
    )


def line_profile(f, sites):
    require(len(sites) == len(set(sites)), "duplicate projective sites")
    sizes = {}
    rich = []
    for line in projective_points(f):
        hit = tuple(p for p in sites if f.dot(line, p) == 0)
        sizes[len(hit)] = sizes.get(len(hit), 0) + 1
        if len(hit) == 4:
            rich.append((line, hit))
    return sizes, rich


def check_repeated_differences():
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for xs in combinations(range(p), 3):
            counts = {}
            for a in xs:
                for b in xs:
                    if a != b:
                        d = (a - b) % p
                        counts[d] = counts.get(d, 0) + 1
            repeated = [d for d, n in counts.items() if n >= 2]
            for d, e in product(repeated, repeat=2):
                require(
                    e in (d, (-d) % p),
                    f"repeated difference failure: {p}, {xs}, {d}, {e}",
                )
            count += 1
    print(f"PASS repeated-difference triples: {count}, primes 3 through 43 (listed)")


def check_grid():
    cells = set(product(range(3), repeat=2))
    cases = 0
    for absent in [set()] + [{p} for p in sorted(cells)]:
        occupied = cells - absent
        rows = [y for y in range(3) if all((x, y) in occupied for x in range(3))]
        require(len(rows) >= 2, f"grid extraction failed: {absent}")
        cases += 1
    print(f"PASS all {cases} 3x3 grids with >=8 occupied cells")


def check_characteristic_two():
    f = Field(2, (1, 1))  # t^2+t+1
    sites = [p for p in projective_points(f) if any(c >= 2 for c in p)]
    require(len(sites) == 14, "F4 minus F2 subplane is not size 14")
    sizes, rich = line_profile(f, sites)
    require(len(rich) == 14, f"characteristic-two witness failed: {sizes}")
    degrees = [sum(p in hit for _, hit in rich) for p in sites]
    require(degrees == [4] * 14, f"unexpected F4 valencies: {degrees}")
    print(
        f"PASS char 2 sharp exception: PG(2,4) minus PG(2,2), 14 sites, {len(rich)} full four-lines; {sizes}"
    )


def check_characteristic_three():
    f = Field(3, (1, 2, 0))  # t^3-t+1, no root in F3
    subplane = projective_points(Field(3, (0,)))
    generic = (1, 3, 9)  # (1,t,t^2), F3-linearly independent
    sites = subplane + [generic]
    require(len(sites) == 14, "characteristic-three witness not size 14")
    sizes, rich = line_profile(f, sites)
    require(len(rich) == 13, f"characteristic-three witness failed: {sizes}")
    require(
        all(generic not in hit for _, hit in rich), "generic point on subplane line"
    )
    print(
        f"PASS char 3 exception: PG(2,3) plus [1:t:t^2] in F27, 14 sites, {len(rich)} full four-lines; {sizes}"
    )


def check_high_site_arithmetic():
    cases = 0
    # Enumerate numbers of sites of degrees 0,1,2,3,4.
    for a in range(15):
        for b in range(15 - a):
            for c in range(15 - a - b):
                for d in range(15 - a - b - c):
                    e = 14 - a - b - c - d
                    incidence = b + 2 * c + 3 * d + 4 * e
                    if incidence >= 52:
                        require(e >= 10, "high-site bound failed")
                        require(
                            b + 2 * c + 3 * d <= 12, "low-site incidence bound failed"
                        )
                        cases += 1
    print(f"PASS all {cases} high-site degree-count patterns with incidence >=52")


def check_eleven_site_sharpness():
    sites = [
        (0, 0),
        (0, 3),
        (0, 4),
        (1, 0),
        (1, 2),
        (1, 4),
        (2, 1),
        (3, 0),
        (3, 3),
        (3, 4),
        (4, 3),
    ]
    require(len(set(sites)) == 11, "eleven-site witness not distinct")
    projections = [
        lambda x, y: x,
        lambda x, y: y,
        lambda x, y: (x - 2 * y) % 5,
        lambda x, y: (x - 3 * y) % 5,
    ]
    for f in projections:
        counts = [sum(f(x, y) == a for x, y in sites) for a in range(5)]
        require(
            sum(c >= 3 for c in counts) >= 3, f"eleven-site sharpness failed: {counts}"
        )
    print(
        "PASS 11-site F5 witness for four triple-rich directions: affine cutoff sharp"
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    check_repeated_differences()
    check_grid()
    check_high_site_arithmetic()
    check_characteristic_two()
    check_characteristic_three()
    check_eleven_site_sharpness()
