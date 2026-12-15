#!/usr/bin/env python3
"""Transfer the second partial's contact to a lower bound on degree."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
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

    def baseline(self):
        """Check the original plane-cap profile before changing multiplicity."""
        if self.den == 16:
            return gp.evaluate(self, self.A0, F(2092712878435, 288))
        return self.evaluate(self.A0)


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


def split(c, A, w, percentages):
    """Cover all actual degrees at the least possible d for quadratic weight w."""
    assert percentages[-1] == 100
    d = (w+3)//4
    floor = lower = c.D*d-w
    previous = 0
    for s in percentages:
        assert previous < s <= 100
        gap = s*(A-c.D+4)//100
        yield band_loss(c.board, A, c.D, d, w, 2, gap, lower)
        lower = max(floor, 10*c.D-40+4*gap)
        previous = s


# A, primary multiplicity, linear and quadratic caps, band percentages.
# A zero removes the entire quadratic weight via the band tests.
TARGETS = (
    (724432191, 39, (21, 18, 15, 9, 2), (), ()),
    (476042473, 43, (28, 26, 23, 20, 15, 10), (0, 0), (80, 94, 100)),
    (313553297, 63, (35, 33, 30, 27, 24, 20, 14, 6), (0, 0), (85, 90, 100)),
    (207581119, 65, (43, 41, 38, 35, 31, 27, 21, 13, 6), (24, 0, 0, 6), (78, 92, 99, 100)),
)


def split_charge(c, A, row, threshold):
    """Recompress away from the common factors in the high-weight case."""
    _, W, v, l, _ = c.primary
    _, U, u, _ = row["source_support"]
    assert not any(c.two) and u == c.board.v
    B = F(c.k*N, A)
    K2 = 4*B**2+2*B+1
    K3 = 8*B**3+K2
    d0, w0 = v//l, W//l
    results = []
    assert 0 < threshold <= w0
    for lower, upper in ((0, threshold-1), (threshold, w0)):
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
        total += row["extras"]
        print("split", c.den, lower, upper, "cap", cap, "envelope", envelope,
              "active", d, w, "ceiling", ceil(total))
        results.append(total)
    return max(results)


def verify(i):
    c = Profile(i)
    ref = c.baseline()
    assert ref['valid'] and ref['critical_cut']['margin'] == c.expected
    A, l, c.one, c.two, percentages = TARGETS[i]
    m, W, v, _, b = c.primary
    c.primary = m, W, v, l, b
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
                assert q == 2 and w in (8, 9, 10)
                bands.append(w)
        w = 4*q+len(limits)
        assert q == 1 or w <= 12
        c.cuts.append(((w+3)//4, w, q, False))
    if c.den == 16:
        envelope, _ = gp.proper_bound(v, W, l)
        print("graded", c.den, "envelope", envelope)
        row = gp.evaluate(c, A, envelope)
    else:
        row = c.evaluate(A)
    assert row['primary_contact_margin'] >= 0
    worst = row['critical_cut']
    assert worst['margin'] > 0
    total = F(row['total_charge'])
    if c.den in (2, 4):
        total = split_charge(c, A, row, 24 if c.den == 2 else 35)
    steps = 1+W//l
    if any(w <= 9 for w in bands):
        assert row['extras'] == steps*N**2
        assert v//l + N*(1+2*c.k*(v//l))//(A-c.D) < N**2
    if 10 in bands:
        # The Y_4^2 coefficient may involve Y_2. Count on the first three slots.
        B = F(c.k*N, A)
        volume = gp.vol(2, v//l, 2)
        assert volume == 6*(v//l)-6 == 786
        extra = steps*volume*(4*B**2+2*B+1)
        total += extra
        print("weight 10", steps, "x", volume, "K2, extra ceiling", ceil(extra))
    assert ceil(total) < BUDGET
    for w in bands:
        margins = [row['source_surplus']-t for t in split(c, A, w, percentages)]
        assert min(margins) > 0
        print("bands", c.den, w, *margins)
    print("rate", c.den, "A", A, "safe", N-A, "first >=", N-A+1, "gain", c.A0-A,
          "v", row['source_support'][2], "contact", row['primary_contact_margin'],
          "ordinary", worst['cut'][:3], worst['margin'], "ceiling", ceil(total), flush=True)
    prev = c.evaluate(A-1)
    if c.den in (2, 4):
        assert prev['critical_cut']['margin'] < 0
        print("A-1 ordinary", prev['critical_cut']['cut'][:3], prev['critical_cut']['margin'])
    else:
        assert prev['primary_contact_margin'] < 0
        print("A-1 contact", prev['primary_contact_margin'])


def controls():
    """Compare cutoff sums with direct enumeration, including empty layers."""
    b = ci.FullPlaneBoard(8, 14, 7, 3)
    monomials = [(sum(e), sum(j*x for j, x in enumerate(e)), e[4])
                 for e in product(range(8), repeat=5) if sum(e) <= 7]
    for d, w, q in [(2, 8, 2), (3, 9, 2), (3, 10, 2), (1, 4, 1), (2, 5, 1)]:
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
