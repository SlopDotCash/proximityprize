"""Direct Taylor, compression, and fourth-power coefficient checks for pp26-fourth.md."""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from math import comb
from random import Random
from unittest.mock import patch

if not __debug__:
    raise SystemExit("Run without -O or -OO to keep verification enabled.")

import probe_mca_quarter_mixed_checks as prior
import probe_pp26_fourth as main

small = prior.a
P = main.q.P


def points(C):
    t, W, L, U, K, M, X = C
    return prior.points((min(t, X), W, L, U, K, M))


def gain(C, r):
    t, W, L, U, K, M, X = C
    return prior.gain((min(t, X), W, L, U, K, M), r)


def boxes():
    rng = Random(26438)
    bands = matrices = 0
    for w in range(1, 13):
        for _ in range(100):
            t = rng.randint(1, w + 1)
            C = (
                t,
                w,
                rng.randint(0, w // 3),
                rng.randint(0, w),
                rng.randint(0, w // 2),
                rng.randint(0, w),
                rng.randint(0, w),
            )
            allowed = points(C)
            ends = {(x - y, y - z, z): y + z + gain(C, (x - y, y - z, z)) for x, y, z in allowed}
            for cutoff in range(w + 1):
                predicted = {r for r, end in ends.items() if end >= cutoff}
                actual = small.compress([v for v in allowed if sum(v) >= cutoff])
                assert predicted == actual, (C, cutoff, predicted ^ actual)
                bands += 1
            order = rng.randint(2, 11)
            assert small.rank(C, order, P) == small.formula(C, order)
            matrices += 1
    print("bands, substitution matrices", bands, matrices)
    for _ in range(24):
        w, L, V, H = rng.randint(4, 13), rng.randint(1, 4), rng.randint(5, 16), 23
        U, K, M = 2 * w // 3, w // 2, rng.randint(w // 2, w)
        X, order = rng.randint(w // 2, w), rng.randint(4, 13)
        N = J = R = R2 = 0
        for t in range(H + 1):
            C = t, w, L, U, K, M, X
            count = len(points(C)) * (H + 1 - t)
            val = small.formula(C, order) * (H + 1 - t)
            R2 += val
            if t <= V:
                N += count
                J += count * t
                R += val
        assert main.sizes(w, L, V, H, U, K, M, X) == (N, J)
        assert main.rank(order, w, L, V, H, U, K, M, X) == R
        assert main.rank(order, w, L, None, H, U, K, M, X) == R2
    print("small global and local counts", 24)


def reduce_vector(pivots, vector):
    while vector:
        key = min(vector)
        scale = vector[key]
        if key not in pivots:
            inv = pow(scale, -1, P)
            pivots[key] = {k: (v * inv) % P for k, v in vector.items()}
            return True
        for k, b in pivots[key].items():
            residue = (vector.get(k, 0) - scale * b) % P
            if residue:
                vector[k] = residue
            else:
                vector.pop(k, None)
    return False


def rows(t, g):
    """Coefficients below contact g in the original free chart at a centred site."""
    result = defaultdict(dict)
    for j, ell in ((0, 0), (1, 0), (0, 1)):
        for i in range(5 - 2 * j - 3 * ell):
            s = t - i - j - ell
            if s < 0:
                continue
            for loc in range(g):
                source = (loc, s, i, j, ell)
                # Expand (T V - T^2 B + T^3 C - T^4 E)^s V^i (2 B)^j (6 C)^ell.
                for b in range(s + 1):
                    for c in range(s - b + 1):
                        for e in range(s - b - c + 1):
                            power = loc + s + b + 2 * c + 3 * e
                            if power >= g:
                                break
                            output = (power, i + s - b - c - e, j + b, ell + c, e)
                            coeff = comb(s, b) * comb(s - b, c) * comb(s - b - c, e)
                            coeff *= (-1) ** (b + e) * 2**j * 6**ell
                            result[output][source] = coeff % P
    return result.values()


def fourth():
    checks = 0
    for g in (6, 7):
        for s in range(8):
            pivots = {}
            for row in rows(s + 4, g):
                reduce_vector(pivots, row)
            for loc, lower in ((0, g), (1, g - 4)):
                if s < lower:
                    assert not reduce_vector(pivots, {(loc, s, 4, 0, 0): 1})
                    checks += 1
    print("fourth-power coefficient vanishing checks", checks)


if __name__ == "__main__":
    fourth()
    with patch.multiple(small, rows=points, gain=gain):
        boxes()
