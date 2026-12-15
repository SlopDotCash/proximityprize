"""Arithmetic certificate for the extra-derivative MCA bound.

All production inequalities are verified with Python integers or Fractions.
The small matrix check uses a prime field solely to test the rank code.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction

from probe_sponsor_mca_shortened_jets import (
    BLS, BUDGET, N, degree, matrix_rank, prefix,
)

# Denominator, agreement, and rows (multiplicity, index, top exponent, total, scalar).
GROUPS = (
    (2, 733202552, (
        (171, 76, 36, 232, 1374754),
        (173, 75, 36, 236, 704477),
        (177, 77, 34, 241, 153469),
        (342, 155, 74, 466, 11560),
    )),
    (4, 489941524, (
        (156, 99, 48, 284, 9193883),
        (158, 98, 48, 288, 1113201),
        (168, 104, 44, 306, 485645),
        (310, 198, 97, 565, 13527),
    )),
    (8, 327989645, (
        (151, 117, 52, 366, 8308507),
        (152, 115, 53, 371, 23076218),
        (158, 121, 50, 386, 263039),
        (297, 232, 103, 725, 18050),
    )),
    (16, 220596046, (
        (147, 139, 56, 480, 3458659),
        (150, 137, 56, 493, 971833),
        (152, 141, 54, 499, 728115),
        (288, 274, 111, 946, 24094),
    )),
)

# Fixed-scalar tangent test, same row format as above.
TRANSVERSE = (
    (2, 732861074, (
        (217, 97, 46, 294, 487741),
        (217, 95, 45, 295, 635901),
        (222, 98, 43, 302, 241967),
        (424, 192, 92, 578, 18050),
    )),
    (4, 489163161, (
        (249, 158, 77, 453, 15564863),
        (274, 171, 73, 499, 1480067),
        (488, 312, 153, 889, 33941),
    )),
    (8, 327025759, (
        (308, 239, 107, 747, 3499078),
        (308, 237, 107, 750, 3706276),
        (313, 244, 104, 762, 2302733),
        (616, 482, 214, 1500, 73192),
    )),
    (16, 219658490, (
        (382, 361, 147, 1242, 2337929),
        (382, 356, 145, 1250, 2602126),
        (387, 363, 143, 1266, 2324023),
        (744, 703, 287, 2435, 152646),
    )),
)


def capped(t, end, top):
    """Count homogeneous monomials with derivative index < end and b2 <= top."""
    return prefix(t, end) - (prefix(t-top-1, end-2*top-2) if t > top else 0)


def kernel(t, a, w, top, c):
    """Construct a kernel subspace using the lines w, v, u-v and the conic."""
    while True:
        # Factor out u^(t-w) if t>w. It has both lower weights zero.
        t = min(t, w)
        a, c = max(a, 0), max(c, 0)
        if t < 0 or top < 0:
            return 0
        b = max(2*t-w, t-top, 0)
        if a+b > 2*t or b+c > 2*t:
            return 0
        if not c:
            break
        if 2*a+c > 2*t:
            i = (2*a+c-2*t+2)//3
            t, a, w, top, c = t-i, a-2*i, w-2*i, top-i, c-i
        elif a > 2*top:
            i = a-2*top
            t, a, w = t-i, a-i, w-i
        elif c > 2*top:
            i = c-2*top
            t, w, c = t-i, w-i, c-i
        elif a+2*b+2*c > 4*t:
            i = min(a+2*b+2*c-4*t, a, (c+1)//2)
            assert i > 0
            t, a, w, top, c = t-2*i, a-i, w-2*i, top-i, c-2*i
        else:
            break
    return max(0, capped(t, w+1, top)-capped(t, a, top)-prefix(t, c))


def rank(t, s, m, w, top):
    cols = capped(t, w+1, top) - capped(t, -s, top)
    rows = prefix(t, m-t-s) - prefix(t, -t-s)
    free = kernel(t, -s, w, top, m-t-s)
    assert 0 <= free <= cols and rows >= 0
    return min(cols-free, rows)


def check_blocks():
    count = 0
    for t in range(10):
        for w in range(2, 11):
            for top in range(1, w//2+1):
                assert capped(t, w+1, top) == sum(
                    min(t-j, w-2*j)+1 for j in range(min(top, t)+1))
                for m in range(1, 11):
                    for s in range(-w, m-t):
                        real = matrix_rank(t, w, s, m, top=top)
                        assert real <= rank(t, s, m, w, top)
                        count += 1
    print(f"Direct matrix check passed on {count} blocks", flush=True)


def surplus(den, agreement, m, w, top, v, height):
    k = N//den
    assert N % den == 0 and k < agreement <= N
    assert 2 <= w and 1 <= top <= w//2 and w+2 <= v <= height
    assert (k-1)*v < m*agreement
    total = 0
    for t in range(v+1):
        count = capped(t, w+1, top)
        cost = sum(rank(t, s, m, w, top) for s in range(-w, m-t))
        total += (height+1-t)*(count*(m*agreement-(k-1)*t)-N*cost)
    assert total > 0
    return total


def verify(den, agreement, rows, *, transverse=False):
    k = N//den
    for row in rows:
        slack = surplus(den, agreement, *row)
        print(f"  {row} slack={slack}", flush=True)
    _, w, top, v, h = map(min, zip(*rows))
    _, wide, _, large, tall = map(max, zip(*rows))
    assert v == rows[0][3]
    theta = Fraction(k*N, agreement)
    assert theta >= v and theta * h >= N-agreement+1
    q = w+2
    jet_degree = 3*h*(2*v-q)*(q*q-max(0, q-2*(top+2))**2)
    if transverse:
        assert h*k >= N-agreement+1 and k >= 4
        assert all(m*agreement < BLS for m, *_ in rows)
    leading = 4*jet_degree*(k if transverse else theta)**3
    extra = 4*h + (v+4)*degree(w, v, h)*(2*theta)**2
    residual = rows[0][4] + (v+1)*degree(wide, large, tall)*(2*theta)**2
    total = leading+extra+residual
    assert total <= BUDGET
    print(f"1/{den} agreement={agreement} safe={N-agreement} "
          f"leading={int(leading)} total={int(total)}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_blocks()
    assert len(GROUPS) == 4
    for group in GROUPS:
        verify(*group)
    assert len(TRANSVERSE) == 4 and sum(len(rows) for _, _, rows in TRANSVERSE) == 15
    print("Fixed-scalar tangent bound")
    for group in TRANSVERSE:
        verify(*group, transverse=True)
