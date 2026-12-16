"""Taylor-Hilbert slices with a cap c on the last derivative exponent.

See docs/research/proximity-gap/hilbert-slices.md for the formulas and
characteristic assumption. Run this script for small independent controls.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: capped_hilbert_slices.py")

if __package__:
    from .hilbert_slices import (
        count, omitted, omitted_sum, partials, progression, tables as base_tables,
    )
else:
    from hilbert_slices import (
        count, omitted, omitted_sum, partials, progression, tables as base_tables,
    )


def tables(limit):
    F, P, Q = base_tables(limit)
    Q[-1][2] = partials(Q[1], 2)
    return F, P, Q


def capped(t, j, c, F):
    if t <= c or j <= 3*(c+1):
        return count(t, j, F)
    return count(t, j, F)-count(t-c-1, j-3*(c+1), F)


def discarded(t, m, T, c, y, F, Q):
    G, H = Q[:2]
    z = T-y
    if z <= c:
        # All monomials with r>c were already discarded by r>=z.
        d = omitted(t, m, T, y, F, Q)
        if t > c:
            d -= count(t-c-1, y-3*(c+1), F)
    else:
        U = min(m+4*(y-t)-3, 2*y)
        v = y-t-1
        d = (G[max(U, 0)]-G[max(U-8*(c+1), 0)]
             - H[max(v, 0)]+H[max(v-2*(c+1), 0)])
    if y <= t+c+2 and 8*y <= 4*t+4*T+4*c+3-m:
        e = y-2*(z+c)
        d += H[max(e+min(z-1, c), 0)]-H[max(e-1, 0)]
    return d


def discarded_sum(t, m, T, c, lo, hi, P, Q):
    """Sum discarded over the half-open interval [lo,hi)."""
    if hi <= lo:
        return 0
    _, _, _, Gsum, Hsum = Q
    # On [split,hi) the moving cap z-1 is tighter than c.
    split = min(hi, max(lo, T-c))
    total = omitted_sum(t, m, T, split, hi, P, Q)
    if t > c:
        total -= (count(t-c-1, hi-3*(c+1), P)
                  - count(t-c-1, split-3*(c+1), P))
    # On [lo,split) discard only up to the fixed cap c.
    middle = min(split, max(lo, (4*t+3-m)//2+1))
    b = m-4*t-3
    total += (progression(Gsum[4], 4, b, lo, middle)
              - progression(Gsum[4], 4, b-8*(c+1), lo, middle)
              + progression(Gsum[2], 2, 0, middle, split)
              - progression(Gsum[2], 2, -8*(c+1), middle, split)
              - progression(Hsum[1], 1, -t-1, lo, split)
              + progression(Hsum[1], 1, -t-1-2*(c+1), lo, split))
    # The mixed inequality saves additional, disjoint monomials.
    top = min(hi, t+c+3, (4*t+4*T+4*c+3-m)//8+1)
    total += (progression(Hsum[3], 3, -2*T-c, lo, min(top, split))
              + progression(Hsum[2], 2, -T-2*c-1, split, top)
              - progression(Hsum[3], 3, -2*T-2*c-1, lo, top))
    return total


def layer(t, W, m, c, F, P, Q):
    """Return a source count and an upper bound on the per-site layer rank."""
    A = capped(t, W+1, c, F)
    if t >= m+W:
        return A, 0
    T = W-m+t+1
    first = max(1, t-m+1)
    lo, hi = first-1, min(W+1, T)
    # If T<=0, use the row count until M reaches W+1, then columns.
    while lo+1 < hi:
        y = (lo+hi)//2
        if (capped(t, m+y-t, c, F) + capped(t, y, c, F)
                - discarded(t, m, T, c, y, F, Q) > A):
            hi = y
        else:
            lo = y
    rank = (capped(t, m+hi-t, c, P)
            - discarded_sum(t, m, T, c, first, hi, P, Q)
            + (W+1-hi)*A - capped(t, W+1, c, P) + capped(t, hi, c, P))
    return A, rank


def counts(m, W, v, c):
    assert m > 0 and W >= 0 and v >= 0 and c >= 0
    F, P, Q = tables(m+W+2)
    hits = moment = rank = 0
    for t in range(v+1):
        a, r = layer(t, W, m, c, F, P, Q)
        hits += a
        moment += t*a
        rank += r
    return hits, moment, rank


def small_control():
    """Compare every active prefix against direct integer enumeration."""
    F, P, Q = tables(40)
    for t in range(13):
        for c in range(6):
            triples = [(i+2*j+3*r, 3*i+2*j+r, j+2*r, r) for i in range(t+1)
                       for j in range(t-i+1) for r in range(min(c, t-i-j)+1)]
            C = {b: sum(w < b for w, _, _, _ in triples) for b in range(-20, 40)}
            for m in range(1, 14):
                for W in range(15):
                    T = W-m+t+1
                    first = max(1, t-m+1)
                    optimal = dropped = 0
                    for y in range(t-m+1, W+1):
                        M = m+y-t
                        b = min(C[W+1]-C[y], C[M])
                        if 1 <= y and M <= W:
                            exact = sum(w < y and (a > 3*t-M or r > W-M or j2 > W-M+c)
                                        for w, a, j2, r in triples)
                            d = discarded(t, m, T, c, y, F, Q)
                            assert d <= exact
                            dropped += d
                            assert discarded_sum(t, m, T, c, first, y+1, P, Q) == dropped
                            b = min(b, C[M]-exact)
                        optimal += b
                    A, rank = layer(t, W, m, c, F, P, Q)
                    assert A == C[W+1] and rank >= optimal >= 0
    print("Small capped Hilbert slice checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    small_control()
