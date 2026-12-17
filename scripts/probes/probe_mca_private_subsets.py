#!/usr/bin/env python3
"""Integer checks and small-grid controls for mca-private-subsets.md."""

from itertools import combinations
from math import comb

from probe_mu64_unit_lattice import require

B = 154095187621958656428822154526901524485
P = 97


def numerical():
    require(comb(131, 65) > B, "mask count")
    require(comb(131, 58) < 2**97 * comb(64, 7), "private subsets")
    require(5*(131-14) > 2*256 and 2*256 < 4*131, "fiber bounds")
    for n in range(131, 147):
        for r in range(n+1):
            if r < 4:
                require(comb(n, r) < B, "short mask")
            else:
                require(comb(n, r-3) <= B*comb(r-1, 3), "three deletions")
    feasible = [(a, b) for a in range(5, 133) for b in range(1, 124)
                if comb(a+b, a-3) > B*comb(a-1, 3)]
    require(min(a for a, _ in feasible) == 50, "minimum selected")
    require(min(b for _, b in feasible) == 45, "minimum missed")
    require(min(a+b for a, b in feasible) == 147, "minimum varying")
    require(123*2**22 + 1 == 515899393, "lifted ceiling")
    print("Feasible quotient sizes after the deletion test", len(feasible))


def evaluate(coeffs, x):
    value = 0
    for c in reversed(coeffs):
        value = (x*value+c) % P
    return value


def vanisher(xs):
    out = [1]
    for x in xs:
        out = [(a-x*b) % P for a, b in zip([0]+out, out+[0])]
    return out


def interpolate(xs, ys):
    result = [0]*len(xs)
    for i, x in enumerate(xs):
        base = vanisher(xs[:i]+xs[i+1:])
        scale = ys[i]*pow(evaluate(base, x), -1, P) % P
        result = [(a+scale*b) % P for a, b in zip(result, base)]
    require(all(evaluate(result, x) == y for x, y in zip(xs, ys)), "interpolation")
    return result


def small_grid():
    # Length 32 with a four-to-one power map and dimension 16.
    grid = [pow(5, 3*i, P) for i in range(32)]
    ys = sorted({pow(x, 4, P) for x in grid})
    require(len(ys) == 8, "quotient order")
    fibers = {y: [x for x in grid if pow(x, 4, P) == y] for y in ys}
    rho = ys[0]
    count = 0
    for t in combinations(ys[1:], 5):
        # Row 1 has degree 4 and row 0 plus 19 times row 1 has degree 3.
        xs = sum((fibers[y] for y in t), [])
        for e in range(1, 4):
            padding = fibers[rho][:e]
            common = vanisher(padding)
            values = [evaluate(common, x) for x in xs]
            row1 = [v*pow(x, 16, P) % P for x, v in zip(xs, values)]
            row0 = [(v*pow(x, 12, P)-19*y) % P for x, v, y in zip(xs, values, row1)]
            folded = [(x+19*y) % P for x, y in zip(row0, row1)]
            require(not any(interpolate(xs+padding, folded+[0]*e)[16:]), "folded lift")
            require(any(interpolate(xs+padding, row1+[0]*e)[16:]), "bad lift")
            # Divide the lifted slope by the common vanisher, then take
            # the constant component in each fiber.
            recovered = [interpolate(fibers[y], [
                row1[i]*pow(values[i], -1, P) % P for i in range(4*j, 4*j+4)
            ])[0] for j, y in enumerate(t)]
            require(interpolate(t, recovered) == [0]*4+[1], "reverse projection")
            for j in range(5):
                word = [pow(y, j, P) for y in t]
                shifted = [y*v % P for y, v in zip(t, word)]
                both = all(not any(interpolate(t, row)[4:]) for row in [word, shifted])
                require(both == (j < 3), "short component test")
            count += 1
    print("Lift and descent controls over F_97", count)


if __name__ == "__main__":
    numerical()
    small_grid()
