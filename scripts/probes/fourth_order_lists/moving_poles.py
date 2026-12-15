"""Exact arithmetic for moving-poles.md. Run with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from fractions import Fraction
from math import comb, isqrt

if __package__:
    from .sixteenth_coset_moments import BLS, BUDGET
else:
    from sixteenth_coset_moments import BLS, BUDGET

N = 2**30
RATES = (2, 4, 8, 16)


def charge(h, r, b):
    """Per degree upper bound from the site discrepancy recurrence."""
    delta = h + 1
    assert 0 < 3 * delta <= N and b >= 1 and r > 0
    assert comb(r + b, b) * (N // 2 - 1) < BLS
    bound = 1
    for _ in range(r):
        bound = 1 + Fraction(N - delta, delta) * b * bound
        if b == 1:  # projective space with linear cuts
            bound = int(bound)
    return int(bound)


def first_slack(r, b):
    lo, hi = 0, N // 3 - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if charge(mid, r, b) <= BUDGET:
            hi = mid
        else:
            lo = mid
    assert charge(lo, r, b) > BUDGET >= charge(hi, r, b)
    return hi


def johnson(n, a, t):
    assert 0 < a <= n and 0 <= t and a * a > n * t
    return n * (a - t) // (a * a - n * t)


def rectangle(degree, d):
    """Find a valid rectangle near the continuous optimum. No optimality needed."""
    x = N * degree * d
    lo, hi = 0, N
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= x:
            lo = mid
        else:
            hi = mid
    assert lo**3 <= x < hi**3
    choices = []
    for h in range(max(1, degree // lo - 5), degree // lo + 6):
        for ell in range(max(1, N // lo - 15), N // lo + 16):
            if ell * d >= N:
                continue
            m = (h + 1) * (ell + 1) - 1
            assert h * N + ell * degree < BLS
            choices.append(((h * N + ell * degree) // m + (m - 1) * d, h, ell))
    return min(choices)


def sparse(width, n, a, d):
    """Each nonmonomial pair ratio has at most d nonzero zeros and d poles."""
    w, h, ell = rectangle(width - 1, d)
    choices = []
    for j in range(1, 31):
        length = 1 << j
        t = max(w, length // 2)
        if a * a > n * t:
            groups = (width + length - 1) // length
            choices.append((groups * johnson(n, a, t), j))
    cap, exponent = min(choices)
    assert cap + 1 <= BUDGET
    return {"cap": cap, "h": h, "ell": ell, "w": w, "exponent": exponent}


def profile(rate):
    k = N // rate
    n = N - k
    r = 15
    assert r * k < BLS
    t = 2 * r - 2
    h = isqrt(n * t) + 1
    newton = [johnson(n, a, t) for a in (h, 2**23, 2**24)]
    assert max(newton) <= BUDGET
    roots = {d: sparse(k, N, k - d, d) for d in (14, 38)}
    d = 256
    fixed = sparse(k, n, 2**27 - d, 2 * d)
    moving = sparse(2 * k - 1, n, 2**27 - 2 * d, 2 * d)
    codegree = 2 * fixed["cap"] + moving["cap"]
    size = isqrt(2 * BUDGET // (codegree + 2))
    assert size + comb(size, 2) * codegree <= BUDGET and size > 5 * 10**17
    return {
        "rate": rate,
        "first": h,
        "newton": newton,
        "roots": roots,
        "fixed": fixed,
        "moving": moving,
        "codegree": codegree,
        "sublist": size,
    }


def main():
    assert BUDGET == 154095187621958656428822154526901524485
    for r in (5, 8, 15):
        print(
            json.dumps(
                {"rank": r + 1, "first": {b: first_slack(r, b) for b in (1, 2, 3, 5)}}
            )
        )
    for rate in RATES:
        print(json.dumps(profile(rate)))


if __name__ == "__main__":
    main()
