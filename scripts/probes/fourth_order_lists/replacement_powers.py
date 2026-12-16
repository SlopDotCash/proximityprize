"""Two fourth-derivative slices isolate one possible common factor.

Run after cross_order.py and contact_relations.py for the existing budgets.
See docs/research/proximity-gap/replacement-powers.md for the rank argument.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: replacement_powers.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from itertools import product
from math import comb

if __package__:
    from .cross_order import BLS, N, PROFILES, charge, fourth
    from .tilted_hilbert_slices import capped, cut_tables, discarded, discarded_sum, tables
else:
    from cross_order import BLS, N, PROFILES, charge, fourth
    from tilted_hilbert_slices import capped, cut_tables, discarded, discarded_sum, tables


def layers(m, W, v, c, B, power=1):
    """Yield jet count and site rank bound for each total degree t."""
    assert 0 <= power < m and W >= 4*power and c >= power and B >= 11*power
    F, P, Q = tables(m+W+2)
    cuts = [cut_tables(W-4*h, c-h, B-11*h, F) for h in range(power+1)]
    for t in range(v+1):
        end = min(W+1, (B+t)//3+1)
        T = end-m+t
        split = min(end, T)
        if t < m+end-1:
            # Any common split works. Use the old h=0 comparison to choose one.
            loss, _ = cuts[0]
            size = capped(t, end, c, F)-loss[end]
            lo = max(0, t-m)
            while lo+1 < split:
                y = (lo+split)//2
                M = m+y-t
                if (capped(t, M, c, F)-loss[M]+capped(t, y, c, F)
                        - discarded(t, m, T, c, y, F, Q) > size):
                    split = y
                else:
                    lo = y
        count = rank = 0
        for h in range(min(t, power)+1):
            b, u, cap = end-4*h, t-h, c-h
            loss, prefix = cuts[h]
            a = capped(u, b, cap, F)-loss[b]
            count += a
            if t >= m+end-1:
                continue
            s = split-4*h
            M = m+s-t
            # The projection of a V4^j term to U4^h loses at most power-h
            # units of derivative weight in the whole monomial.
            reduced = m-power
            first = max(1, t-m+1)
            start = max(1, u-reduced+1)
            rank += capped(u, M, cap, P)-prefix[max(0, M)]
            rank += ((b-s)*a-capped(u, b, cap, P)+prefix[b]
                     + capped(u, s, cap, P)-prefix[max(0, min(first, s))])
            rank -= discarded_sum(u, reduced, b-reduced+u, cap, start, s, P, Q)
        yield count, rank


def counts(m, W, v, c, B, power=1):
    size = moment = rank = 0
    for t, (a, r) in enumerate(layers(m, W, v, c, B, power)):
        size += a
        moment += t*a
        rank += r
    return size, moment, rank


def direct_rank(m, t, y, terms, prime=65537):
    """Eliminate columns from Y0=T Z0 and Yi=Z(i-1)+T Zi at the origin."""
    pivots = {}
    for i, j, r, h, w in terms:
        a, x = t-i-j-r-h, w-y
        if x < 0 or x+a >= m:
            continue
        column = {}
        for p, q, u, v in product(range(i+1), range(j+1), range(r+1), range(h+1)):
            e = x+a+p+q+u+v
            if e < m:
                key = (e, a+i-p, p+j-q, q+r-u, u+h-v, v)
                column[key] = comb(i, p)*comb(j, q)*comb(r, u)*comb(h, v) % prime
        while column:
            lead = min(column)
            value = column[lead]
            if not value:
                del column[lead]
            elif lead in pivots:
                for key, coeff in pivots[lead].items():
                    column[key] = (column.get(key, 0)-value*coeff) % prime
            else:
                inv = pow(value, -1, prime)
                pivots[lead] = {key: inv*coeff % prime for key, coeff in column.items()}
                break
    return len(pivots)


def small_control():
    blocks = 0
    for m, W, c, B, power in [(2, 4, 1, 11, 1), (6, 9, 1, 18, 1),
                              (9, 8, 2, 19, 1), (11, 10, 2, 22, 1),
                              (4, 9, 2, 22, 2), (10, 12, 3, 30, 2)]:
        for t, (size, rank) in enumerate(layers(m, W, 12, c, B, power)):
            terms = [(i, j, r, h, i+2*j+3*r+4*h)
                     for h in range(min(power, t)+1)
                     for r in range(min(c, t)-h+1)
                     for j in range(t-r-h+1) for i in range(t-j-r-h+1)
                     if i+2*j+3*r+4*h <= W and 2*i+5*j+8*r+11*h <= B]
            assert size == len(terms)
            actual = 0
            for y in range(t-m+1, W+1):
                actual += direct_rank(m, t, y, terms)
                blocks += 1
            assert rank >= actual, (m, W, c, B, power, t, rank, actual)
    print(blocks, 'origin blocks checked by elimination.', flush=True)


def verify(row, base, expected):
    den, m, W, v, c, B, A, *_, l = row
    den4, m4, W4, v4, _, b4, _, L4, _, _ = base
    k, a = N//den, A-1
    assert den == den4 and L4+(l-1)*(a-k+1) <= m4*a
    assert 2*W+v+1 < BLS and (k-1)*v < m*a
    size, moment, rank = counts(m, W, v, c, B)
    surplus = m*a*size-(k-1)*moment-N*rank
    assert surplus == expected > 0
    total = charge(den, a, W4, v4, l, b4, W, v)
    assert total+10**36 < BLS
    print('1/'+str(den), 'errors', N-a, 'size', size, 'moment', moment,
          'site rank', rank, 'surplus', surplus, 'remaining', int(BLS-total), flush=True)


if __name__ == '__main__':
    small_control()
    surpluses = (356078516370962082805578896, 9611293756325597778512924195,
                 15357790467924917140510983036, 17027166919378371261161893771)
    assert len(PROFILES) == len(fourth.PROFILES) == len(surpluses) == 4
    for profile, base, expected in zip(PROFILES, fourth.PROFILES, surpluses):
        verify(profile, base, expected)
