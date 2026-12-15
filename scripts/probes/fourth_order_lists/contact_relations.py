"""A rank saving when fourth jets satisfy local equations.

Run after cross_order.py for its source and rank counts. This file
checks the extra savings at the next error. See contact-relations.md.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if __package__:
    from .cross_order import BLS, N, PROFILES, charge, fourth
else:
    from cross_order import BLS, N, PROFILES, charge, fourth


def boxes(m, W, v, c, B, steps=42):
    """Count disjoint integer boxes in (U3,U2,U1), summing U0 exactly."""
    if min(m, W, v, c, B) < 0:
        return 0
    dt, zt, yt = (max(1, i//steps) for i in (min(c, m//4), W//2, W))
    total = 0
    for d in range(dt, min(c, m//4)+1, dt):
        for z in range(zt, (W-3*d)//2+1, zt):
            for y in range(yt, W-3*d-2*z+1, yt):
                ur = W-y-2*z-3*d
                br = B-2*y-5*z-8*d
                if br < 0:
                    break
                # Use Y3 for p of the U2, Y2 for q of the U1 and Y1 for u of the U0.
                p = min(z, c-d, ur, br//3)
                q = min(y, ur-p, br//3-p)
                u = min(ur-p-q, (br-3*(p+q))//2)
                t = m-4*d-3*(z-p)-2*(y-q)
                if t >= 0:
                    total += max(0, min(v-y-z-d, u+t)+1)
    return total*dt*zt*yt


def saving(m, W, v, c, B, w, parts=32):
    """Rank units from T^(m-i) times powers of a relation of weight <= w."""
    end = min(m//(w+1), W//(3*w//4), B//(2*w), c//(w//4), v//w)
    total = lo = 0
    for j in range(1, parts+1):
        i = end*j//parts
        # The same vectors work at every index in (lo,i].
        total += (i-lo)*boxes(m-i-w*i, W-(3*w//4)*i, v-w*i, c-(w//4)*i, B-2*w*i)
        lo = i
    return total


def check(row, base, expected):
    den, m, W, v, c, B, A, L, rank, src, size, l = row
    den4, m4, W4, v4, _, b4, _, L4, _, _ = base
    k = N//den
    a = A-1
    assert den == den4 and L4+(l-1)*(a-k+1) <= m4*a
    assert (k-1)*v+m <= m*a <= L
    total = charge(den, a, W4, v4, l, b4, W, v)
    assert total + 10**36 < BLS
    deficit = N*rank-src+size*(L-m*a)
    assert deficit >= 0
    limits = []
    for w in (W4//l+4, W4//l+5*(v4//l)):
        gain = saving(m, W, v, c, B, w)
        assert 0 < gain < rank
        limits.append(deficit//gain)
    assert tuple(limits) == expected
    print('1/'+str(den), 'errors', N-a, 'max sites of order <5', limits[0],
          'max sites independent of U4', limits[1], 'words remaining', int(BLS-total))


if __name__ == '__main__':
    expected = ((511, 4848), (717, 6573), (1072, 10646), (1640, 18833))
    assert len(PROFILES) == len(fourth.PROFILES) == len(expected)
    for row, base, bounds in zip(PROFILES, fourth.PROFILES, expected):
        check(row, base, bounds)
