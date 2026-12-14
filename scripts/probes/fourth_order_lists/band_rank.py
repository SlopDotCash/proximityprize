"""Production integer checks for the tilted band and two x-plane tails.

See docs/research/proximity-gap/band-rank.md. Run with --small to run
direct controls only. All rank estimates and charges here are integers
or exact fractions.
"""
from sys import argv

if __package__:
    from . import cross_order as cross
    from . import tilted_hilbert_slices as base
    from .hilbert_slices import partials
else:
    import cross_order as cross
    import tilted_hilbert_slices as base
    from hilbert_slices import partials


# Agreement, third-order degree, fourth-order multiplicity, cutoff, rank.
EXPECTED = {
    2: (725378325, 182639, 47, 98709482405219, 75109585305877583356835),
    4: (478372115, 393631, 64, 105735545150681, 1884846486845476574924709),
    8: (315774387, 479951, 89, 64417974910824, 2091576006034388984982837),
    16: (209534495, 562952, 87, 37779069277407, 1783878828745412812643942),
}


def pairs(e):
    """Number of nonnegative pairs with a+2b <= e, for e >= -1."""
    return (e+2)**2//4


def tail_saving(d, F, left, right):
    """Use 3d surviving planes, in ratio approximately 1:3."""
    l = (3*d+2)//4
    return max(0, F[4*d] - left[l] - right[3*d-l])


def tables(m, W, c, B):
    F, P, Q = base.tables(m+W+2)
    loss, prefix = base.cut_tables(W, c, B, F)
    left = [0]
    right = [0]
    for i in range(W+1):
        left.append(left[-1]+pairs(3*i))
        right.append(right[-1]+pairs(i))
    tails = partials([tail_saving(d, F, left, right) for d in range(W//4+1)], 4)
    cuts = partials([pairs(e-1) for e in range(W+1)], 4)
    return F, P, Q, loss, prefix, tails, cuts


def split(t, m, W, c, B, tab):
    """Reproduce the original split so all savings use its row interval."""
    F, _, Q, loss, *_ = tab
    b = min(W+1, (B+t)//3+1)
    A = base.capped(t, b, c, F)-loss[b]
    T = b-m+t
    first = max(1, t-m+1)
    lo, hi = first-1, min(b, T)
    while lo+1 < hi:
        y = (lo+hi)//2
        M = m+y-t
        if (base.capped(t, M, c, F)-loss[M]+base.capped(t, y, c, F)
                - base.discarded(t, m, T, c, y, F, Q) > A):
            hi = y
        else:
            lo = y
    return first, hi, b


def gain(t, m, W, c, B, first, hi, b, tab):
    """Bound the additional saving on [first, hi)."""
    *_, prefix, tails, cuts = tab
    if hi <= first:
        return 0, 0, 0
    Y = hi-1
    M = m+Y-t
    z = b-M
    U = 3*(Y-1)-3*t+M
    assert 1 <= Y < b and 1 <= M < b

    # At low t, use i+3r <= B+t-3M. The intervals can be subdivided
    # at will. Use the worst end for r and sum over y by stride four.
    if t < W:
        savings = 0
        e = Y-B-t+3*M-1
        while e > 0 and Y >= first:
            low = max(0, (U+7)//8, (Y-t)//2)
            high = min(z-1, c, (z+c-1-(e-1)//2)//2)
            step = min(256, Y-first+1)
            savings += max(0, high-low+1)*(cuts[e]-cuts[max(0, e-4*step)])
            Y -= step
            e -= 4*step
            U -= 4*step
            z += step
        return savings, 0, 0

    # At high t, count i>=s by an unrestricted weighted simplex. The
    # following tests guarantee that it avoids all earlier discards.
    if U > 0:
        return 0, 0, 0
    # If the previous discards vanish, the tilt loss can be reclaimed.
    tilt = (prefix[hi]-prefix[first] if Y <= 3*z and 2*(Y-1) < 3*(z+c) else 0)
    d = Y+M//3-b
    if d <= 0 or Y < 4*d or 4*d > 3*min(z, c+1) or 2*(4*d-1) >= 3*(z+c):
        return 0, 0, tilt
    if tilt and 6*(Y-1)+2*(4*d-1) > 3*B:
        return 0, 0, tilt
    # When y increases by three, d increases by four.
    planes = 0
    for y in range(max(first, hi-3), hi):
        D = y+(m+y-t)//3-b
        n = (y-first)//3+1
        planes += tails[max(D, 0)]-tails[max(D-4*n, 0)]
    return 0, planes, tilt


def counts(m, W, v, c, B):
    tab = tables(m, W, c, B)
    F, P, Q, loss, prefix, *_ = tab
    count = moment = rank = stripe = planes = tilt = 0
    for t in range(v+1):
        first, hi, b = split(t, m, W, c, B, tab)
        a = base.capped(t, b, c, F)-loss[b]
        count += a
        moment += t*a
        if t >= m+b-1:
            continue
        M = m+hi-t
        # The same rank summation as base.layer, sharing the split.
        r = (base.capped(t, M, c, P)-prefix[M]
             - base.discarded_sum(t, m, b-m+t, c, first, hi, P, Q)
             + (b-hi)*a - base.capped(t, b, c, P) + prefix[b]
             - prefix[first] + base.capped(t, hi, c, P))
        rank += r
        if first < hi:
            x, y, z = gain(t, m, W, c, B, first, hi, b, tab)
            assert x+y+z <= r
            stripe += x
            planes += y
            tilt += z
    # Also return the size of the top jet layer for truncation.
    return count, moment, rank, stripe, planes, tilt, a


def verify(p, q):
    den, m, W, v, c, B, old, cutoff, old_rank, old_source, old_size, l = p
    den4, m4, W4, v4, _, b4, _, L4, rank4, source4 = q
    N, budget = cross.N, cross.BLS
    k = N//den
    D = k-1
    size, moment, r, x, y, z, a = counts(m, W, v, c, B)
    assert (size, size*cutoff-D*moment, r) == (old_size, old_source, old_rank)
    rank = r-x-y-z
    # Truncate the constant-support rank-zero top layers if necessary.
    while True:
        L = (N*rank+D*moment)//size+1
        if D*v < L:
            break
        assert v >= W+m
        size -= a
        moment -= v*a
        v -= 1
    A = (L+m-1)//m
    source = size*L-D*moment
    assert D*v < L <= m*A and source-size <= N*rank < source
    while L4+(l-1)*(A-D) > m4*A:
        l -= 1
    assert den4 == den and N % den == 0 and 6 <= k < A < old < N
    assert 4 <= l <= m4 and l**3 <= 108*(l-3)**2
    assert max(l*(10*v4+b4*W4), 2*W+v+1, N, 4*v) < budget
    assert D*v4 < L4 and N*rank4+L4 < source4
    assert L4+(l-1)*(A-D) <= m4*A
    # Recompute the unchanged order-four count.
    actual = upper = 0
    for t, (count, rr) in enumerate(cross.fourth.layers(m4, W4, v4)):
        actual += count*(L4-D*t)
        upper += rr
    assert (actual, upper) == (source4, rank4)
    cost = cross.charge(den, A, W4, v4, l, b4, W, v)
    _, off = cross.fourth.cost(den, A, W4, v4, l, b4, pinned=True)
    assert 2*off < cost < budget
    assert (A, v, l, L, rank) == EXPECTED[den]
    print('1/'+str(den), 'safe', N-A, 'extra', old-A, 'A', A, 'v', v, 'l', l,
          'L', L, 'rank', rank, 'source', source, 'size', size, 'surplus', source-N*rank,
          'savings', x, y, z, 'charge', -(-cost.numerator//cost.denominator), flush=True)



def small_control():
    """Compare each improved row interval to independent elimination."""
    tested = 0
    extra = [0, 0, 0]
    for m, W, c, B in ((20, 16, 4, 39), (16, 16, 4, 38), (13, 16, 4, 37),
                       (14, 16, 3, 30), (9, 10, 2, 20), (5, 8, 0, 15)):
        tab = tables(m, W, c, B)
        F, _, Q, loss, *_ = tab
        for t in range(max(0, m-W+1), m+W):
            first, hi, b = split(t, m, W, c, B, tab)
            saved = gain(t, m, W, c, B, first, hi, b, tab)
            if not sum(saved):
                continue
            triples = [(i, j, r, i+2*j+3*r) for i in range(t+1)
                       for j in range(t-i+1) for r in range(min(c, t-i-j)+1)
                       if i+2*j+3*r <= W and 2*i+5*j+8*r <= B]
            actual = upper = 0
            for y in range(first, hi):
                M = m+y-t
                upper += (base.capped(t, M, c, F)-loss[M]+loss[y]
                          - base.discarded(t, m, b-m+t, c, y, F, Q))
                actual += base.direct_rank(m, t, y, triples)
                tested += 1
            assert actual <= upper-sum(saved), (m, W, c, B, t, actual, upper, saved)
            extra = [u+v for u, v in zip(extra, saved, strict=True)]
    assert all(extra)
    print(tested, 'origin blocks on improved intervals, savings', extra, flush=True)


if __name__ == '__main__':
    if argv[1:] not in ([], ['--small']):
        raise SystemExit('usage: band_rank.py [--small]')
    small_control()
    if '--small' not in argv:
        for p, q in zip(cross.PROFILES, cross.fourth.PROFILES, strict=True):
            verify(p, q)
