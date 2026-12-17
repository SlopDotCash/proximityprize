#!/usr/bin/env python3
"""Reproduce the reciprocal shadow and pencil estimates with rational arithmetic."""

from fractions import Fraction as Q
from math import ceil, comb

B = 154095187621958656428822154526901524485
N = 254
K = 32
PAIRS = N*(N-1)
TOTAL = comb(N, K)


def check(test):
    if not test:
        raise ArithmeticError("arbitrary block certificate failed")


def moment(b):
    # S(T) is dominated by the average of the prices of the 33 shadows.
    def saving(j):
        return Q((b-j)*j*(j-1), 2*(j+1))

    p = [Q(0)]
    for j in range(1, 33):
        p.append(max(Q(0), (33*saving(j)-j*p[-1])/(33-j)))
    p[-1] = max(p[-1], saving(33))
    for j in range(1, min(b, 33)+1):
        check(j*p[j-1]+((33-j)*p[j] if j < 33 else 0) >= 33*saving(j))
    k = Q(PAIRS, b*(b-1))
    tail = Q(0)
    for j in range(min(K, b)+1):
        h = sum(comb(b-j, i)*comb(N-b-j, K-j-i)*price
                for i, price in enumerate(p))/comb(N-2*j, K-j)
        if j == 0:
            mean = h*k
        elif j == 1:
            linear = h*(N-1)/(b-1)
        else:
            tail += comb(b, j)*Q(comb(N-2*j, K-j), TOTAL)*h*h
        p = [y-x for x, y in zip(p, p[1:])]
    return mean, linear, tail*k


def certificate(stats, low, high, i, t, v):
    # Exact elimination for a nonnegative multiple of each geometric constraint.
    lower, upper = [(Q(0), Q(0))], []
    ymin, ymax = Q(0), None
    rows = []

    def constrain(a, b):
        # a * y <= b
        nonlocal ymin, ymax
        if a > 0:
            ymax = b/a if ymax is None else min(ymax, b/a)
        elif a < 0:
            ymin = max(ymin, b/a)
        elif b < 0:
            return False
        return ymax is None or ymin <= ymax

    for b in range(2, high+1):
        m, u, r = stats[b]
        w = Q(PAIRS*max(2*b-i-1, 0)**2, 4*b*(b-1)**2)-N+Q(i*i, 4)
        d = Q(low*(N-low), PAIRS)-Q(1, b)
        var = Q(141, 10)*(u-v)**2+r
        a = m+(t+Q(7765, 1000)*var/t)/2-1699
        rows.append((a, w, d))
        if w == 0:
            if not constrain(-d, -a):
                return False
        else:
            (lower if w > 0 else upper).append((a/w, -d/w))
    for a, b in lower:
        for c, d in upper:
            if not constrain(b-d, c-a):
                return False
    y = ymin
    z = max(a+b*y for a, b in lower)
    check(y >= 0 and z >= 0 and all(a <= z*w+y*d for a,w,d in rows))
    return True


def split_line(stats, ell):
    o = N-ell
    a = Q(ell*(ell-1), PAIRS)
    cross = Q(2*ell*o, PAIRS)

    def value(b, spread):
        m, _, r = stats[b]
        return m+110+Q(7765, 440000)*(Q(141, 10)*spread+r)

    main = value(ell, (stats[ell][1]-43-45*Q(o, ell-1))**2)
    fixed = []
    for b in range(2, ell+1):
        v = stats[b][1]
        for j in (0, 1):
            p = Q(2*j, b)
            spread = p*(v-43+45)**2+(1-p)*(v-43-45*Q(ell, o-1))**2
            defect = a*main+(1-a)*value(b, spread)-1701
            slope = (1-a)*p-cross
            check(slope != 0)
            fixed.append((b, b-j, defect/slope, -1/slope))

    cells = 0
    while cells**2 < 4*o:
        left = Q(cells, 2)
        cells += 1
        lower, upper = [], []
        for b, t, x, y in fixed:
            w = left**2-o
            if t >= 2 and 2*t > cells:
                w += (1-a)*PAIRS*Q((2*t-cells)**2, 4*b*(b-1)*(t-1))
            (lower if y < 0 else upper).append((x, w*y))
        # y in the dual inequality is unrestricted. Find a nonnegative
        # multiplier z of the outside incidence inequality by elimination.
        z = Q(0)
        for p, q in lower:
            for r, s in upper:
                if s > q:
                    z = max(z, (p-r)/(s-q))
        check(max(p+q*z for p,q in lower) <= min(r+s*z for r,s in upper))
    return cells


def small():
    check(Q(TOTAL, 33*B) < Q(8765, 1000))
    lower = Q(33*221, 2)+1-Q(comb(N, 33), B)
    check(lower > 1699)
    check(Q(32*222*252, 253*506) < Q(141, 10))
    stats = {b: moment(b) for b in range(2, 118)}
    for low, high in [(2, 66), (67, 79), (80, 87)]:
        failures = []
        for i in range(32):
            t, v = 430, 46
            if low == 2 and i >= 18:
                t, v = (300, 52) if i == 18 else ((205, 65) if i <= 24 else (190, 67))
            if not certificate(stats, low, high, i, t, v):
                failures.append(i)
        print("Line sizes", low, high, "failures", failures)
        check(not failures)
    cells = sum(split_line(stats, ell) for ell in range(88,118))
    print("Outside incidence cells verified", cells)
    check(cells == 752 and lower > Q(1701789, 1000))
    print("Required mean above", int(1000*lower), "/1000")


def layer(n, ell, w, a):
    outside = n-ell
    b = 33-a
    if b > outside or a > ell:
        return Q(0)
    inside_shadow = ell-a+1 if a else 0
    outside_shadow = outside-b+1 if b else 0
    limit = Q(comb(ell, a)*comb(outside, b), max(inside_shadow, outside_shadow))
    if not a or not b:
        return limit
    u = outside-b+1
    for t in range(1, 11):
        def weight(j):
            return min(Q(1), Q(t*comb(t+j, j), (t+1)*u))
        if weight(a) < 1:
            continue
        loss = max([Q(0)]+[j*(1-weight(j)) for j in range(2, a)])
        e = min(outside, ceil((w-ell)*loss))
        delta = weight(min(2, a))
        price = sum(comb(e, j)*comb(outside-e, b-1-j)/(b-1-j+delta)
                    for j in range(b))
        limit = min(limit, Q(t*comb(ell, a-1), a)*price)
    return limit


def moving():
    h = 2**22
    w = h+1-253
    n = 256*h
    check(Q(512*h*(h+2), 7)+34*(h+2)**2 < Q(107156, 1000)*w*(w-2))
    check(348*w-54*253*118**2 > n)
    check(w*w > n*14*253)
    check(n*(w-14*253) < 327*(w*w-n*14*253))
    check(256*256 == 2**16)
    m, d, D = h+1, h+2, 253
    for l, s, cap, frac, many in [(51, 1, 219511098, 50812, 3),
                                  (16, 2, 75750508, 36121, 17)]:
        q = (l+1)*(s+1)-1
        height = q*(l+s)*D
        check(3*height < h and (s == 1 or 18*height < h))
        check((l+s)*d+height+2*q*D == cap)
        check((many-1)*m+(q-many+1)*(height+(2+2*s)*D) <= cap)
        check(100000*cap < frac*q*m)
    e, E = 32*D, 36*D
    for a, k, rank in [(9, 19, comb(20, 2)), (10, 21, comb(21, 2))]:
        L = rank*E
        C = L+(a+1)*D
        check(2*C+e < h+1 and (2*(a+1)-k)*(L+1)-rank*E == 1)
        if a == 9:
            check(w-(d+D-w)-Q(10*d+C, k) > Q(451*m, 1000))
        else:
            check(2*D+Q(11*d+C, k) < Q(546*m, 1000))
    check(w-34*D-(d+D-w) == m-9362)
    check(38*D == 9614 and w-34*D-2*(d+D-w) == m-9869)


def large():
    h = 2**22
    check(224*(h+1) > 224*h+1)
    for n, w, s in [(253, 111, Q(1, 32)), (254, 108, Q(1, 256))]:
        check(31*(1+2*s) > 32 or (n-31)*(1+2*s) > 224+Q(1, h))
        check(256*s+Q(512, 7)*(1-s)+34*(1-s)**2 < w)
        bounds = [(sum(layer(n, ell, w, a) for a in range(34)), ell)
                  for ell in range(88, 108)]
        worst, ell = max(bounds)
        print(n, "largest layer sum at", ell, "upper millionths", ceil(worst*10**6/B))
        check(worst < B)


if __name__ == "__main__":
    check(1000*comb(256, 32) < 674*B*comb(34, 32))
    check(2*comb(255, 33) < 137*(33-Q(33, 104))*B*Q(998291, 1000000))
    check(253*3*5526 < 2**22+1)
    moving()
    small()
    large()
