#!/usr/bin/env python3
"""Exact integer replay for the shortened second-order MCA bounds.

This checks the interpolation inequalities and the final field-size arithmetic.
The algebraic argument is in sponsor-mca-interpolation-progress.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_sponsor_mca_shortened_jets.py")


from fractions import Fraction
from math import comb

N = 2**30
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128

# rate denominator, agreement, multiplicity, index cap, jet cap, scalar height
PROFILES = (
    (2, 734509715, 151, 65, 206, 8812),
    (4, 491720884, 137, 85, 250, 10411),
    (8, 329597971, 131, 99, 321, 14170),
    (16, 222253763, 121, 107, 399, 17826),
)


# Same agreement threshold within a group. Each tuple is (m,W,v,H).
GROUPS = (
    (2, 733449946, ((149, 65, 203, 39389142), (297, 133, 405, 8887))),
    (4, 490250391, ((136, 85, 248, 52933793), (269, 171, 491, 10330))),
    (8, 328304273, ((132, 102, 320, 849079), (133, 100, 325, 435963),
                    (258, 201, 631, 13802))),
    (16, 221061314, ((121, 113, 396, 5973088), (123, 111, 405, 465763),
                     (237, 223, 780, 16588))),
)


def prefix(t, end):
    """Count (u,v) with u+v <= t and u+2v < end."""
    if end <= 0:
        return 0
    full = (t + 1) * (t + 2) // 2
    if end > 2 * t:
        return full
    if end <= t + 1:
        return (end + 1) ** 2 // 4
    return full - (2 * t - end + 2) ** 2 // 4


def split_rank(t, shift, m, width, columns):
    """Cover low powers of U2 by columns, high powers of B by rows.

    The boundary is a convenient choice. Validity needs no optimality.
    """
    s = shift
    b = min(width // 2, t, (1 - s) // 2,
            max(1, -s - t, min((1 - s) // 2, m // 3 - t - s),
                min(t - width - s, m - t - 3*s - 2*width - 2)))
    high_columns = prefix(t - b, width + 1 - 2*b) - prefix(t - b, -s - 2*b)
    high_rows = prefix(t - b, m - t - s - b) - prefix(t - b, -t - s - b)
    assert 0 <= b <= t and 0 <= high_columns <= columns and high_rows >= 0
    return columns - high_columns + high_rows


def divisible_kernel(t, w, a, c, i, j):
    """Kernel vectors divisible by w_var^i (uv+u w_var-v^2)^j."""
    n = t - i - 2*j
    if n < 0 or 2*i + 2*j > w or a + j > w:
        return 0
    # Count all residual monomials in the index interval. Impose at most
    # one equation per output monomial strictly below the residual order.
    inputs = prefix(n, w-2*i-2*j+1) - prefix(n, a-2*i-j)
    assert inputs >= 0
    return max(0, inputs - prefix(n, c-i-2*j))


def conic_kernel(t, w, a, c):
    """Two trial multiplicity pairs. Neither has to be optimal."""
    i, j = max(0, 2*a+c-2*w-2), max(0, a+2*c-2*w-2)
    return max(divisible_kernel(t, w, a, c, i, j),
               divisible_kernel(t, w, a, c, 0, j))


def kernel_dimension(t, a, b, c):
    """Exact line/conic recurrence from mca-line-conic-rank.md."""
    while t >= 0:
        a, b, c = max(a, 0), max(b, 0), max(c, 0)
        if a+b > 2*t or b+c > 2*t:
            return 0
        if a == 0 or c == 0:
            break
        if a+(c+1)//2 > min(t, 2*t-b):
            t, a, c = t-1, a-2, c-1
        elif (a+1)//2+b+c > 2*t:
            t, a, b, c = t-2, a-1, b-2, c-2
        else:
            break
    if t < 0:
        return 0
    dim = (t+1)*(t+2)//2 - sum(prefix(t, order) for order in (a, b, c))
    assert dim >= 0
    return dim


def matrix_rank(t, width, s, m, p=65537, *, top=None):
    """Exact elimination of the block in coordinates (V-B+E,V,B)."""
    basis = {}
    for b1 in range(t+1):
        for b2 in range(t-b1+1):
            if (top is not None and b2 > top) or not -s <= b1+2*b2 <= width:
                continue
            u = t-b1-b2
            row = {}
            for e in range(u+1):
                for b in range(u-e+1):
                    if 0 <= s+t+b2+b+2*e < m:
                        coeff = (-1)**b * comb(u, e) * comb(u-e, b) % p
                        if coeff:
                            row[b+b2, e] = coeff
            while row:
                pivot = min(row)
                if pivot not in basis:
                    scale = pow(row[pivot], -1, p)
                    basis[pivot] = {k: v*scale % p for k, v in row.items()}
                    break
                scale = row[pivot]
                for k, v in basis[pivot].items():
                    x = (row.get(k, 0) - scale*v) % p
                    if x:
                        row[k] = x
                    else:
                        row.pop(k, None)
    return len(basis)


def interpolation(den, agreement, m, width, cap, height, split):
    k = N // den
    assert N % den == 0 and k < agreement <= N
    assert 2 <= width < cap <= height and cap <= k and k < BLS
    assert (k - 1) * cap < m * agreement
    surplus = 0
    moment = 0
    for t in range(cap + 1):
        c = prefix(t, width + 1)
        # Independent direct count for the source slices.
        assert c == sum(min(t - b, width - 2 * b) + 1
                        for b in range(min(t, width // 2) + 1))
        rank = 0
        for shift in range(-width, m - t):
            columns = c - prefix(t, -shift)
            rows = prefix(t, m - t - shift) - prefix(t, -t - shift)
            rank_cut = min(rows, columns)
            if split:
                nullity = kernel_dimension(t, -shift, 2*t-width, m-t-shift)
                assert 0 <= columns-nullity <= rank_cut
                if shift < 0:
                    assert nullity >= conic_kernel(t, width, -shift, m-t-shift)
                    assert columns-nullity <= split_rank(t, shift, m, width, columns)
                rank_cut = columns-nullity
            rank += rank_cut
        delta = c * (m * agreement - (k - 1) * t) - N * rank
        surplus += delta
        moment += t * delta
    assert surplus > 0 and (height + 1) * surplus > moment
    return surplus, moment


def degree(width, cap, height):
    q = width + 1
    assert q <= cap
    return 3 * height * q**2 * (2 * cap - q)


def profile(den, agreement, m, width, cap, height):
    k = N // den
    surplus, moment = interpolation(den, agreement, m, width, cap, height, False)
    deg = degree(width, cap, height)
    theta = Fraction(2 * k * N, agreement)
    top = max(N - agreement + 1, theta)
    assert theta >= cap
    charge = 4 * height + deg * top * theta * (theta + cap + 3)
    assert charge <= BUDGET
    print(f"1/{den} safe={N-agreement} surplus={surplus} moment={moment} "
          f"slack={(height+1)*surplus-moment} degree={deg} "
          f"floor(charge)={int(charge)}")


def group(den, agreement, profiles):
    k = N // den
    print(f"1/{den} safe={N-agreement} using {len(profiles)} interpolants")
    for row in profiles:
        surplus, moment = interpolation(den, agreement, *row, True)
        print(f"  {row}: surplus={surplus} moment={moment} "
              f"slack={(row[-1]+1)*surplus-moment}")
    _, width, cap, height = map(min, zip(*profiles))
    _, wide, large, tall = map(max, zip(*profiles))
    assert cap == profiles[0][2]
    theta = Fraction(2 * k * N, agreement)
    top = max(N - agreement + 1, theta)
    assert theta >= cap
    common = 4 * height + degree(width, cap, height) * top * theta * (theta + cap + 3)
    other = profiles[0][3] + (cap + 1) * degree(wide, large, tall) * top * theta
    print(f"  common={int(common)} residual={int(other)} total={int(common+other)}")
    assert common + other <= BUDGET


def check_small_blocks():
    """Independently expand the support of (TV - T^2 B/2 + T^3 E)^a V^u B^b."""
    checked = strict = 0
    for m in range(1, 13):
        for width in range(2, 11):
            for t in range(11):
                for s in range(-width, m - t):
                    columns = []
                    rows = set()
                    for u in range(t + 1):
                        for b in range(t + 1 - u):
                            if not -s <= u + 2 * b <= width:
                                continue
                            columns.append(b)
                            a = t - b - u
                            for e in range(a + 1):
                                for j in range(a - e + 1):
                                    if s + t + b + j + 2 * e < m:
                                        rows.add((b + j, e))
                    c = prefix(t, width + 1) - prefix(t, -s)
                    r = prefix(t, m - t - s) - prefix(t, -t - s)
                    assert c == len(columns) and r >= len(rows)
                    actual = matrix_rank(t, width, s, m)
                    assert actual == c - kernel_dimension(t, -s, 2*t-width, m-t-s)
                    if s < 0:
                        best = min(sum(j >= l for j, _ in rows)
                                   + sum(b < l for b in columns) for l in range(t + 1))
                        assert best <= split_rank(t, s, m, width, c)
                        nullity = conic_kernel(t, width, -s, m-t-s)
                        cover = min(split_rank(t, s, m, width, c), c, r)
                        assert actual <= min(cover, c - nullity)
                        strict += c - nullity < cover
                    checked += 1
    assert strict > 0
    print(f"Direct checks for {checked} blocks, {strict} strict conic improvements")


def main():
    if not __debug__:
        raise SystemExit("Run this integer verifier with Python assertions enabled.")
    check_small_blocks()
    print(f"BLS budget={BUDGET}")
    for row in PROFILES:
        profile(*row)
    for row in GROUPS:
        group(*row)


if __name__ == "__main__":
    main()
