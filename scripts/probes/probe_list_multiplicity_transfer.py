#!/usr/bin/env python3
"""Transfer the second partial's contact to a lower bound on degree."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil

from fourth_order_lists import coupled_incidence as ci
from fourth_order_lists import graded_primary as gp

N = 2**30
BUDGET = ci.fi.hm.tq.base.BLS
# Published inputs from coupled-incidence and plane-cap, plus reference margins.
DATA = (
    (724493494, 17685913755502089, 22062862200325073220, 63624520480655974165),
    (476146007, 52638986006690597, 81529956447361130160, 161016944529483864579),
    (313667699, 334290166596813304, 142578021388890532924, 15831640263804716958),
    (207650793, 541467661842871322, 251396107935830997475, 2194431628956415710779),
)


class Profile(ci.Certificate):
    """Use published ranks and recompute the source moments and every charge."""

    def __init__(self, index):
        self.index = index
        self.den = 2**(index+1)
        self.k = N//self.den
        self.D = self.k-1
        self.A0, r4, r, self.expected = DATA[index]
        _, (m, W, v, _, _), self.aux, _, _ = ci.fi.PROFILES[index]
        l, b, self.one, self.two = ci.PARAMETERS[index]
        if self.den == 16:
            l = 66
            self.one = (42, 39, 36, 33, 29, 24, 18, 10)
            self.two = (22, 15, 8)
        self.primary = m, W, v, l, b
        prim = ci.FullPlaneBoard(m, W, v, W//4)
        z = prim.count(v, W, W//4)
        p = v*z-sum(prim.count(t, W, W//4) for t in range(v))
        self.L = (self.D*p+N*r4)//(z-1)+1
        assert self.D*v < self.L and self.L*z > self.D*p+N*r4+self.L
        self.board = ci.FullPlaneBoard(*self.aux)
        self.board.r = r
        self.moments = lru_cache(maxsize=8)(self.moments)
        self.cuts = ci.cuts_for(self.one, self.two)

    def baseline(self, A):
        return gp.evaluate(self, A, F(2092712878435, 288)) if self.den == 16 else self.evaluate(A)

def band_loss(b, A, D, d, w, q, gap, lower):
    """Sum the widths with a supplied lower bound on the actual weighted degree."""
    total = 0
    for i in range(1, min(b.v//d, b.W//w, b.c//q)+1):
        v, W, c = b.v-i*d, b.W-i*w, b.c-i*q
        L = b.m*A+W-i*(lower+gap)
        if L+gap <= 0:
            break
        hi = min(v, (L+gap-1)//D)
        lo = min(v, max(-1, L//D))
        full = b.count(lo, W, c) if lo >= 0 else 0
        total += gap*full
        for t in range(lo+1, hi+1):
            more = b.count(t, W, c)
            total += (L+gap-D*t)*(more-full)
            full = more
    return total

def split(c, A, d, w, q, frac):
    """Use a common contact allowance in each of two ranges of actual degree."""
    gap = A-c.D+4
    part = int(frac*gap)
    low = c.D*d-w
    high = 10*c.D-40+4*part
    return (band_loss(c.board, A, c.D, d, w, q, part, low),
            band_loss(c.board, A, c.D, d, w, q, gap, max(low, high)))

# A zero marks an entire quadratic weight treated by both degree bands.
TARGETS = (
    (724432191, (21, 18, 15, 9, 2), ()),
    (476089761, (27, 25, 22, 19, 15, 9), (0, 0)),
    (313617644, (34, 31, 29, 26, 22, 18, 12, 4), (0, 0)),
    (207631557, (42, 40, 37, 33, 30, 25, 19, 11), (22, 0, 9)),
)


def half_charge(c, A):
    """Recompress away from the common factors in the high-weight case."""
    _, W, v, l, _ = c.primary
    _, U, u, _ = c.aux
    B = F(c.k*N, A)
    K2 = 4*B**2+2*B+1
    K3 = 8*B**3+K2
    d0, w0 = v//l, W//l
    results = []
    for lower, upper in ((0, 23), (24, w0)):
        cap = W-l*lower
        V, T = 2*v//l, 2*cap//l
        envelope, _ = gp.proper_bound(v, cap, l)
        singular = F(5*d0*w0**4, 24) if lower else 0
        off = gp.vol(4, v, W)*K2+(gp.vol(3, V, T)+envelope+singular)*K3
        cells = [(0, 0, F(0))]
        for w, top in enumerate(c.one, 4):
            for d in range((w+3)//4, top+1):
                cells.append((d, w, ci.linear(A, d, w)))
        charges = []
        for d, w, mult in cells:
            s, t = d0-d, upper-w
            assert 4 <= t and 2*t-7 <= 2*(s-1)
            charges.append((off+ci.deletion(s, t, u, U)*B**3+mult*B**4, d, w))
        total, d, w = max(charges)
        print("half", lower, upper, "envelope", envelope, "active", d, w, "ceiling", ceil(total))
        results.append(total)
    return max(results)


def verify(i):
    c = Profile(i)
    ref = c.baseline(c.A0)
    assert ref['valid'] and ref['critical_cut']['margin'] == c.expected
    A, c.one, c.two = TARGETS[i]
    m, W, v, l, b = c.primary
    assert 4 <= l <= m and l**3 <= 108*(l-3)**2 and b >= 10
    assert 6 <= c.k < A < N and l*(10*v+b*W) < BUDGET
    c.cuts = []
    bands = []
    for q, limits in ((1, c.one), (2, c.two)):
        for w, d in enumerate(limits, 4*q):
            if d:
                assert 4*d >= w
                c.cuts.append((d+1, w, q, False))
            else:
                assert q == 2 and w in (8, 9)
                bands.append(w)
        w = 4*q+len(limits)
        assert q == 1 or w <= 12
        c.cuts.append(((w+3)//4, w, q, False))
    row = c.baseline(A)
    assert row['primary_contact_margin'] >= 0
    worst = row['critical_cut']
    assert worst['margin'] > 0
    total = F(row['total_charge'])
    if i == 0:
        total = half_charge(c, A)
    if i == 1:
        envelope, _ = gp.proper_bound(v, W, l)
        total = F(gp.evaluate(c, A, envelope)['total_charge'])
    assert total <= BUDGET
    if bands:
        assert row['extras'] == (1+W//l)*N**2
        assert v//l + N*(1+2*c.k*(v//l))//(A-c.D) < N**2
    for w in bands:
        margins = [row['source_surplus']-t for t in
                 split(c, A, (w+3)//4, w, 2, F(17, 20))]
        assert min(margins) > 0
        print("bands", c.den, w, *margins)
    print("rate", c.den, "A", A, "first >=", N-A+1, "gain", c.A0-A,
          "v", row['source_support'][2], "contact", row['primary_contact_margin'],
          "ordinary", worst['cut'][:3], worst['margin'], "ceiling", ceil(total), flush=True)
    prev = c.baseline(A-1)
    assert prev['primary_contact_margin'] < 0 or prev['critical_cut']['margin'] < 0



def controls():
    """Compare cutoff sums with direct enumeration, including empty layers."""
    b = ci.FullPlaneBoard(8, 14, 7, 3)
    monomials = [(sum(e), sum(j*x for j, x in enumerate(e)), e[4])
                 for e in product(range(8), repeat=5) if sum(e) <= 7]
    for d, w, q in [(2, 8, 2), (3, 9, 2), (1, 4, 1), (2, 5, 1)]:
        for D, A in [(6, 8), (7, 11), (9, 12)]:
            for gap in (1, 4, 13):
                for extra in (0, 5, 19):
                    lower = D*d-w+extra
                    exact = 0
                    for i in range(1, b.c+1):
                        for degree, wt, last in monomials:
                            if (degree+i*d <= b.v and wt+i*w <= b.W and last+i*q <= b.c):
                                L = b.m*A+b.W-i*w-i*(lower+gap)-D*degree
                                exact += max(0, L+gap)-max(0, L)
                    assert exact == band_loss(b, A, D, d, w, q, gap, lower)
                    if not extra:
                        assert exact == ci.fi.hm.loss(b, A, D, d, w, q, gap, shift=b.W)
    # For each backward term allowed by its order, verify the two-copy loss.
    for r in range(201):
        for h in range(min(2, r//5)+1):
            assert 5*(r-h) >= 4*r


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    controls()
    for i in range(4):
        verify(i)
