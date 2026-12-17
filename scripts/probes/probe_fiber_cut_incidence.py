#!/usr/bin/env python3
"""Exact regression checks for FiberCutIncidence; no production cutoff claimed."""

from fractions import Fraction
from itertools import product
from math import gcd, prod

from flint import nmod_poly


def price(r, u, b, nu, W, n, A, k):
    loss = max(0, u * nu + b * W - u - b * r)
    cost = max(u, b + 2 * loss)
    R = Fraction(k * n * cost, A)
    weights = [u + b * i for i in range(r + 1)]
    return weights, R, Fraction(u * nu + b * W) * R**r / prod(weights)


def main():
    arithmetic = 0
    for r, u, b, nu, W in product(range(6), range(1, 7), range(5), range(4), range(8)):
        k, A, n = r + 1, r + 3, 12
        w, R, B = price(r, u, b, nu, W, n, A, k)
        assert max(w) <= R
        # Independent piecewise integer expression; no truncated subtraction.
        c2 = max(u, b, b + 2 * (u * (nu - 1) + b * (W - r)))
        assert R * A == k * n * c2
        assert B * A**r * prod(w) == (u * nu + b * W) * (k * n * c2) ** r
        for t in (1, 2, 7, 100):
            wt, Rt, Bt = price(r, t * u, t * b, nu, W, n, A, k)
            assert wt == [t * x for x in w] and Rt == t * R and Bt == B
        arithmetic += 1
    w, R, B = price(3, 100, 100, 1, 3, 8, 4, 4)
    assert prod(w) == 2400000000 and R == 800 and prod(w) > R
    assert B == Fraction(256, 3)

    fibers = curves = 0
    for p in (3, 7, 13, 31, 61):
        X = nmod_poly([0, 1], p)
        field_polynomial = X**p - X
        for w in ((1, 1), (2, 3), (3, 3), (2, 2, 2), (1, 2, 3, 4)):
            gamma = tuple((2 * i + 1) % p for i in range(len(w)))
            for targets in product((0, 1, 2), repeat=len(w)):
                roots = [[x for x in range(p) if pow(x, a, p) == t % p] for a, t in zip(w, targets)]
                for a, t, rr in zip(w, targets, roots):
                    d = gcd(a, p - 1)
                    expected = 1 if t % p == 0 else (d if pow(t, (p - 1) // d, p) == 1 else 0)
                    assert len(rr) == expected
                    # A second implementation counts distinct field roots as
                    # gcd degree, including inseparable power equations.
                    assert (X**a - t).gcd(field_polynomial).degree() == len(rr)
                U = list(product(*roots))
                assert len(U) == prod(map(len, roots)) <= max(w) ** len(w)
                for x in U:
                    assert tuple((pow(z, a, p) + c) % p for z, a, c in zip(x, w, gamma)) == tuple(
                        (t + c) % p for t, c in zip(targets, gamma)
                    )
                if len(w) == 2:
                    for degree in (1, 2, 3):
                        for c in range(p):
                            count = sum((y - pow(x, degree, p) - c) % p == 0 for x, y in U)
                            assert count <= degree * max(w)
                            curves += 1
                fibers += 1

    rational = 0
    for p in (3, 7, 13, 31):
        images = {}
        for x in range(1, p):
            for z in range(p):
                y = (pow(x, -1, p), z * pow(x, -1, p) % p)
                images.setdefault(y, []).append((x, z))
        assert all(len(v) == 1 for v in images.values())
        # Removing q!=0 from x^2=y0*x, x*z=y1*x adds the entire base line x=0.
        base = [(0, z) for z in range(p)]
        assert all(x * x % p == 0 and x * z % p == 0 for x, z in base)
        # Homogeneous affine cones keep the scaling orbit, unlike projective charts.
        cone = [(t, 2 * t % p, t) for t in range(1, p)]
        assert len(cone) == p - 1
        assert all(
            x * pow(t, -1, p) % p == 1 and z * pow(t, -1, p) % p == 2 % p for x, z, t in cone
        )
        rational += len(images)

    # The coordinate-degree condition cannot simply be removed: three points
    # in one cubic-power fibre on a degree-one line exceed degree(P)*R at R=2.
    roots = [x for x in range(7) if pow(x, 3, 7) == 1]
    assert len(roots) == 3 > 2
    # Sharp ambient example: two quadratic coordinates, four points, R^2=4.
    assert prod(sum(pow(x, 2, 13) == 1 for x in range(13)) for _ in range(2)) == 4
    print(
        f"PASS: {arithmetic} exact scaling/price profiles; {fibers} finite-field fibers; "
        f"{curves} curve intersections; {rational} rational chart fibers; boundary obstructions."
    )
    print("Independent FLINT gcd root counts and integer price cross-checks passed.")
    print("Finite-field tests are regressions, not characteristic-transfer or prize evidence.")


if __name__ == "__main__":
    main()
