#!/usr/bin/env python3
"""Check both first-prime four-head quotient cuts with integer arithmetic."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from itertools import product

N = 1 << 30
P = 365375409332725729550921208179070755120141565953


def interval(rows, degrees):
    """Intersect c*x >= u for each row (c,u) and inclusive integer endpoints."""
    lo, hi = degrees
    for c, u in rows:
        if c > 0:
            lo = max(lo, -((-u)//c))
        elif c < 0:
            hi = min(hi, u//c)
        elif u > 0:
            return None
    return (lo,hi) if lo <= hi else None


def verify():
    quarter = N-480946859
    half = N-313174699
    K = N//4-2
    assert 96*quarter == 53*N-32 and 24*half == 17*N-8
    assert 2*N*(N//2-2) < P and N+16*(N//14) < P
    # Nonlinear image and a proper triple for every four-head improvement.
    assert 3*quarter > N+2*K
    assert 3*half > N+2*(N//2-2)
    degree_floor = 4*quarter-2*N+4  # weaker by 1/2 than the written bound
    assert degree_floor > 5*N//24
    assert 12*quarter-6*N-4*(K-degree_floor)+2 > 0
    assert 12*half-6*N-4*(N//2-2)+2 > 0
    # At quarter rate the non-monomial component would have too many points.
    assert 8*quarter-2*N-6*K >= 11*N//12+9
    assert (3*(8*quarter-2*N-6*K)+2)-2*N == 3*N//4+30
    assert 8*quarter-2*N-6*K > 2*N//3+2*(K//2-1)
    # For each possible dyadic inner degree >= N/32 check every raw triple count.
    tested = []
    for r in (N//32, N//16, N//8, N//4, N//2, N):
        for d in range(2, K//r + 1):
            if d*r < degree_floor:
                continue
            for a in range(2*d+1):
                z = K-d*r
                x = 12*quarter-6*N-4*z+2
                v = 12*quarter-3*N-8*z+1
                assert x > 3*a*r or v > 3*(6*d-a)*r
                tested.append((r,d,a))
    print("Quarter inner power-of-two checks",len(tested), "maximum possible degree", N//64)

    # At half rate take the maximum of the two lower lines and clear denominators.
    # The lower envelope meets at 12m=5N+40. m is the total projective degree.
    assert 6*(3*N+26)-(5*N+40) == 13*N+116
    assert 2*(4*N+38)+(5*N+40) == 13*N+116
    # A nontrivial component forces 36*(r-1) >= N+116.
    d_max = (N//2-2)//(1+(N+116+35)//36)
    assert d_max == 17
    cases = []
    for d in range(2,d_max+1):
        for a in range(1,2*d+1-(d%2)):
            rows = [
                (6*a-8*d, N+12),
                (20*d-6*a, 3*N+26),
                (6-8*d+3*a, -N+18),
                (6+2*d, N+32),
                (12+2*d-3*a, -N+38),
                (18-6*d, -2*N+56),
            ]
            bound = interval(rows, (1,(N//2-2)//d))
            if bound:
                cases.append((d,a,*bound))
    assert max(d for d,a,x,y in cases)==13
    assert min(x for d,a,x,y in cases)==N//32+1
    print("Non-dihedral half-rate necessary intervals")
    for d,a,x,y in cases:
        print("outer", d, "triple targets", a, "inner from", x, "through", y)
    # If the triple targets lie on a projective copy of the q roots,
    # the power Wronskian requires (8d-2q-8)r <= N-16.
    q = 16
    assert (8*7-2*q-8)==6*12-8*7
    for d in range(8,19):
        for a in range(1, min(q,2*d)+1):
            assert interval([(6*a-8*d, N+12), (20*d-6*a, 3*N+26),
                             (2*q+8-8*d, -N+16)], (1,(N//2-2)//d)) is None
    for q,d,a in product(range(2,65), range(1,65), range(129)):
        if 10*d >= 4*q+16 and a <= min(q,2*d):
            assert 8*d-2*q-8 >= 6*a-8*d or 3*(8*d-2*q-8) >= 20*d-6*a
    print("Both incidence cuts and the septic arithmetic passed.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    verify()
