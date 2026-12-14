"""Check local multiplicity costs on all primary factors.

See docs/research/proximity-gap/primary-multiplicity.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_multiplicity.py")


import json
from fractions import Fraction

if __package__:
    from . import separant_ladder as ladder
    from .primary_cylinder import phi288
else:
    import separant_ladder as ladder
    from primary_cylinder import phi288


RATIO = Fraction(101, 200)


def guards(v, W, ell, dmax, weights, ratio=RATIO):
    """Use the smaller exponent in the squared relation and clear denominators."""
    weights = tuple(weights)
    assert weights and min(weights) >= 0 and ell >= 2 and 0 <= dmax
    checked = 0
    for r in range(ell):
        z2 = min(r, ell - r)
        assert all(
            e * (2 * max(0, ell - r * e) + z2 * (e - 1)) >= 2 * (ell - r)
            for e in range(1, ell + 2)
        )
        for d in (0, dmax):
            x = v - ell * d
            V = 2 * x // ell
            assert V == 2 * v // ell - 2 * d
            for w in weights:
                y = W - ell * w
                T = 2 * y // ell
                assert 4 * ell <= y <= x and V >= T + 1
                rhs = phi288(V, T + 1, V, T, V, T)
                for j in range(4, min(T, y // max(1, r)) + 1):
                    G = j + 1
                    b = 2 * (y - r * j) + z2 * (j - 4)
                    for si, s in ((0, 1), ((V, 1) if 2 * r <= ell else (x, r))):
                        a = 2 * (s * x - r * si) + z2 * (si - s)
                        E = max(si, s * G)
                        lhs = (
                            G
                            * G
                            * (
                                12 * G * (si * b + a * j)
                                + (36 * E - 25 * G * s) * j * b
                            )
                        )
                        num = lhs * T
                        den = rhs * 2 * (ell - r) * j * s
                        assert num * ratio.denominator <= den * ratio.numerator, (
                            r,
                            d,
                            w,
                            j,
                            si,
                            s,
                            Fraction(num, den),
                        )
                        checked += 1
    return checked


CAPS_18 = (
    (
        118,
        116,
        114,
        112,
        110,
        108,
        106,
        103,
        101,
        99,
        96,
        93,
        91,
        88,
        85,
        81,
        78,
        74,
        70,
        65,
        60,
        55,
        48,
        41,
        34,
        25,
        16,
    ),
    (
        109,
        107,
        105,
        102,
        100,
        97,
        95,
        92,
        90,
        87,
        84,
        80,
        77,
        73,
        69,
        64,
        59,
        54,
        47,
        40,
        33,
        24,
        15,
    ),
    (98, 96, 93, 91, 88, 85, 82, 79, 75, 71, 67, 63, 58, 52, 46, 38, 31, 22, 13),
    (86, 83, 80, 76, 73, 69, 65, 60, 55, 49, 43, 36, 28, 20, 11),
    (69, 65, 60, 55, 50, 44, 37, 30, 23, 14),
    (41, 35, 28, 21, 13),
)


def verify():
    data = ladder.pc.charge(
        18, CAPS_18, ladder.partitions, multiplicity=(60, guards, RATIO)
    )
    assert data["cells"] == 6116 and data["checks"] == 546568
    assert data["first_failure_floor"] == 869257974
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
