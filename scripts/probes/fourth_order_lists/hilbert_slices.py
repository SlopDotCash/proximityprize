"""Fast upper bounds for uncapped third-order Taylor ranks.

Use counts(m, W, v) for a constant support. The result is the triple
(source count per unit of cutoff, first moment of jet degree, rank bound).
Run this file directly for small independent checks.

The rank proof is in docs/research/proximity-gap/hilbert-slices.md.
It requires characteristic zero or greater than 2*W+v+1.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hilbert_slices.py")

if __package__:
    from .repeated_derivatives import count, layer as ordinary_layer
else:
    from repeated_derivatives import count, layer as ordinary_layer


def partitions(limit, weights):
    # Number of nonnegative triples with weighted sum strictly below j.
    a = [0] + [1]*limit
    for w in weights:
        for j in range(w+1, limit+1):
            a[j] += a[j-w]
    return a


def partials(a, step):
    b = a.copy()
    for j in range(step, len(a)):
        b[j] += b[j-step]
    return b


def tables(limit):
    """Use limit >= m+W+2, or m+max(W(t))+2 for a varying cap."""
    F = partitions(limit, (1, 2, 3))
    P = [0] + partials(F, 1)
    G = partitions(2*limit, (3, 4, 8))
    H = partitions(limit, (1, 1, 2))
    # Each stride occurs as a slope in the formula for omitted_sum.
    Q = (G, H, {a: partials(F, a) for a in (2, 3, 4)},
         {a: partials(G, a) for a in (2, 4, 10, 12)},
         {a: partials(H, a) for a in (1, 3)})
    return F, P, Q


def omitted(t, m, T, y, F, Q):
    """A lower bound for the number of discarded monomials, M=m+y-t.

    Assume 1 <= y <= W, 1 <= M <= W and write z = W-M+1 = T-y.
    The first discard consists of i+2j+3r<y, i+j+r<=t, r>=z.
    For the second take r<z, 3i+2j+r>3t-M.  Write a=t-i-j-r
    and l=y-t+a-j-2r-1=y-i-2j-3r-1.  In l,j,r coordinates
      3l+4j+8r < m+4(y-t)-3,   l+2j+3r < y,   l+j+2r >= y-t-1.
    The first inequality with the cutoff lowered to at most 2y implies
    the second. Subtract all violations of the third with r<z, even if
    they fail the first, for a valid lower bound.
    """
    G, H = Q[:2]
    z = T-y
    U = min(m+4*(y-t)-3, 2*y)
    v = y-t-1
    return ((count(t-z, y-3*z, F) if t >= z else 0)
            + G[max(U, 0)] - G[max(U-8*z, 0)]
            - H[max(v, 0)] + H[max(v-2*z, 0)])


def progression(prefix, slope, offset, lo, hi):
    """Sum of A[slope*y+offset] on lo <= y < hi, extended by zero."""
    if hi <= lo:
        return 0
    return prefix[max(slope*(hi-1)+offset, 0)]-prefix[max(slope*(lo-1)+offset, 0)]


def omitted_sum(t, m, T, lo, hi, P, Q):
    """Sum omitted over the half-open interval [lo,hi) in constant time."""
    if hi <= lo:
        return 0
    _, _, Fsum, Gsum, Hsum = Q
    # Expand C(t-z,y-3z) by Gaussian binomial inclusion-exclusion.
    # The four slopes are 4,3,2,1 after substituting z=T-y.
    a = max(lo, T-t)
    if hi <= a:
        total = 0
    elif hi <= t+1:
        total = progression(Fsum[4], 4, -3*T, a, hi)
    else:
        total = (progression(Fsum[4], 4, -3*T, a, hi)
                 - sum(progression(Fsum[3], 3, -2*T-t-i, a, hi) for i in (1, 2, 3))
                 + sum(progression(Fsum[2], 2, -T-2*t-i, a, hi) for i in (3, 4, 5))
                 - progression(P, 1, -3*t-6+1, a, hi))
    # U = min(4y+m-4t-3, 2y). Split where the two affine functions meet.
    middle = min(hi, max(lo, (4*t+3-m)//2+1))
    c = m-4*t-3
    total += (progression(Gsum[4], 4, c, lo, middle)
              - progression(Gsum[12], 12, c-8*T, lo, middle)
              + progression(Gsum[2], 2, 0, middle, hi)
              - progression(Gsum[10], 10, -8*T, middle, hi)
              - progression(Hsum[1], 1, -t-1, lo, hi)
              + progression(Hsum[3], 3, -t-1-2*T, lo, hi))
    return total


def layer(t, W, m, F, P, Q):
    """Use any split into a Hilbert row interval and a column interval."""
    T = W-m+t+1
    first, end = max(1, t-m+1), min(W+1, T)
    if end <= first:
        return ordinary_layer(t, W, m, F, P)
    A = count(t, W+1, F)
    lo, hi = first-1, end
    while lo+1 < hi:
        y = (lo+hi)//2
        if count(t, m+y-t, F) + count(t, y, F) - omitted(t, m, T, y, F, Q) > A:
            hi = y
        else:
            lo = y
    # Below first, y <= 0 inside the layer and the row bound is C(t,M).
    # At and above hi, including M>W, use just the number of columns.
    rank = (count(t, m+hi-t, P) - omitted_sum(t, m, T, first, hi, P, Q)
            + (W+1-hi)*A - count(t, W+1, P) + count(t, hi, P))
    return A, rank


def counts(m, W, v):
    assert m > 0 and W >= 0 and v >= 0
    F, P, Q = tables(m+W+2)
    hits = moment = rank = 0
    for t in range(v+1):
        a, r = layer(t, W, m, F, P, Q)
        hits += a
        moment += t*a
        rank += r
    return hits, moment, rank


def small_control():
    """Check the sums and final upper bound against direct monomial counts."""
    F, P, Q = tables(40)
    for t in range(15):
        triples = [(i+2*j+3*r, 3*i+2*j+r, r) for i in range(t+1)
                   for j in range(t-i+1) for r in range(t-i-j+1)]
        C = {j: sum(w < j for w, _, _ in triples) for j in range(-20, 40)}
        for m in range(1, 16):
            for W in range(16):
                T = W-m+t+1
                first = max(1, t-m+1)
                optimal = dropped = 0
                for y in range(t-m+1, W+1):
                    M = m+y-t
                    b = min(C[W+1]-C[y], C[M]-C[y-t])
                    if 1 <= y and M <= W:
                        exact = sum(w < y and (a > 3*t-M or r > W-M)
                                    for w, a, r in triples)
                        d = omitted(t, m, T, y, F, Q)
                        assert d <= exact
                        dropped += d
                        assert omitted_sum(t, m, T, first, y+1, P, Q) == dropped
                        b = min(b, C[M]-exact)
                    optimal += b
                A, rank = layer(t, W, m, F, P, Q)
                assert A == C[W+1] and rank >= optimal >= 0
    print("Small Hilbert slice checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    small_control()
