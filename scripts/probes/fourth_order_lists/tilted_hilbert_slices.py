"""An extra degree condition on third-order Taylor rank profiles.

See docs/research/proximity-gap/hilbert-slices.md. Run this file to
compare the bound against direct elimination of small origin matrices.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: tilted_hilbert_slices.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from math import comb

if __package__:
    from .capped_hilbert_slices import capped, discarded, discarded_sum, tables
else:
    from capped_hilbert_slices import capped, discarded, discarded_sum, tables


def cut_tables(W, c, B, F):
    # Additional linear inequality 3w-(i+j+r)<=B for w=i+2j+3r.
    loss = [0]
    prefix = [0]
    for w in range(W+1):
        d = 3*w-B-1
        miss = capped(d, w+1, c, F)-capped(d, w, c, F) if d >= 0 else 0
        loss.append(loss[-1]+miss)
        prefix.append(prefix[-1]+loss[-2])
    return loss, prefix


def layer(t, W, m, c, B, F, P, Q, loss, prefix):
    # From weight b on, the lower bound on i+j+r exceeds t or w>W.
    b = min(W+1, (B+t)//3+1)
    A = capped(t, b, c, F)-loss[b]
    if t >= m+b-1:
        return A, 0
    T = b-m+t
    first = max(1, t-m+1)
    lo, hi = first-1, min(b, T)
    while lo+1 < hi:
        y = (lo+hi)//2
        M = m+y-t
        # Bound the low-weight projection by enlarging the support.
        if (capped(t, M, c, F)-loss[M]+capped(t, y, c, F)
                - discarded(t, m, T, c, y, F, Q) > A):
            hi = y
        else:
            lo = y
    M = m+hi-t
    # Prefix contributions at hi cancel between row and column intervals.
    rank = (capped(t, M, c, P)-prefix[M]
            - discarded_sum(t, m, T, c, first, hi, P, Q)
            + (b-hi)*A - capped(t, b, c, P) + prefix[b]
            - prefix[first] + capped(t, hi, c, P))
    return A, rank


def counts(m, W, v, c, B):
    """Return source count per unit cutoff, first moment and rank bound."""
    assert m > 0 and min(W, v, c, B) >= 0
    F, P, Q = tables(m+W+2)
    loss, prefix = cut_tables(W, c, B, F)
    hits = moment = rank = 0
    for t in range(v+1):
        a, r = layer(t, W, m, c, B, F, P, Q, loss, prefix)
        hits += a
        moment += t*a
        rank += r
    return hits, moment, rank


def direct_rank(m, t, y, triples, p=65537):
    """Independent elimination after Y0=T Y1-T²Y2+T³Y3+T⁴Z."""
    pivots = {}
    for i, j, r, w in triples:
        if w < y:
            continue
        x = w-y
        a = t-i-j-r
        col = {}
        for z in range(a+1):
            for v in range(a-z+1):
                for u in range(a-z-v+1):
                    h = a-z-v-u
                    power = x+4*z+3*v+2*u+h
                    if power < m:
                        coefficient = (-1)**u * comb(a, z)*comb(a-z, v)*comb(a-z-v, u)
                        col[power, i+h, j+u, r+v, z] = coefficient % p
        while col:
            top = min(col)
            f = col[top]
            if not f:
                del col[top]
            elif top in pivots:
                for key, value in pivots[top].items():
                    col[key] = (col.get(key, 0)-f*value) % p
            else:
                inv = pow(f, -1, p)
                pivots[top] = {key: inv*value % p for key, value in col.items()}
                break
    return len(pivots)


def small_control():
    # In these examples 2W+t+1 is well below the elimination prime.
    F, P, Q = tables(50)
    blocks = 0
    for m, W, c, B in [(2, 0, 0, 0), (7, 5, 0, 11), (4, 9, 2, 22),
                       (7, 8, 2, 19), (10, 6, 2, 18), (9, 8, 2, 14),
                       (11, 9, 3, 21), (13, 12, 3, 28)]:
        loss, prefix = cut_tables(W, c, B, F)
        for t in range(14):
            triples = [(i, j, r, i+2*j+3*r) for i in range(t+1)
                       for j in range(t-i+1) for r in range(min(c, t-i-j)+1)
                       if i+2*j+3*r <= W and 2*i+5*j+8*r <= B]
            A, rank = layer(t, W, m, c, B, F, P, Q, loss, prefix)
            assert A == len(triples)
            b = min(W+1, (B+t)//3+1)
            for j in range(b+1):
                assert sum(w < j for _, _, _, w in triples) == capped(t, j, c, F)-loss[j]
            actual = 0
            for y in range(t-m+1, W+1):
                actual += direct_rank(m, t, y, triples)
                blocks += 1
            assert rank >= actual, (m, W, c, B, t, rank, actual)
    print(blocks, "origin blocks checked by elimination.")


if __name__ == "__main__":
    small_control()
