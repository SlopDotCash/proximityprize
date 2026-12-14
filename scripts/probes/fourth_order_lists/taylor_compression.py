"""Reference counts for docs/research/proximity-gap/taylor-compression.md.

These functions count only the evaluation part of the local Taylor rank.
All arithmetic uses Python integers.
"""

if __name__ == "__main__:
    import sys as _sys
    if len(_sys.argv) > 1:
            _sys.exit("usage: taylor_compression.py")

import itertools


def limits(t, W, M, c, j, a, r):
    """Inclusive x endpoints after compression in the last three coordinates."""
    d = j + a + r
    U = W - 2 * r - a - max(0, a + r - (W - M))
    L = max(d, (M + 3 * j + 2 * a + r + 3) // 4, (M - c + 2 * j + a + r + 2) // 3)
    R = min(
        t, U - d, 2 * U - M - r + c - a - 2 * j, (3 * U - M - r - 2 * a - 3 * j) // 2
    )
    return L, R


def widths(t, W, M, c, y):
    """Yield nonempty fibers of the compressed set below weight y."""
    w = W - M
    for r in range(min(c, w, (y - 1) // 4) + 1):
        for a in range(min(w + c - 2 * r, (y - 1 - 4 * r) // 3) + 1):
            for j in range((y - 1 - 4 * r - 3 * a) // 2 + 1):
                L, R = limits(t, W, M, c, j, a, r)
                if R >= L:
                    yield j, a, r, min(y - 2 * j - 3 * a - 4 * r, R - L + 1)


def exact(t, W, M, c, y):
    """Rank on the band M through W at a single weight cutoff y."""
    return sum(length for _, _, _, length in widths(t, W, M, c, y))


def triangular(x):
    return max(x, 0) * (x + 1) // 2


def progression(b, d, n):
    """Sum triangular(b + k*d) for 0 <= k < n, including signed steps."""
    if d < 0:
        b, d = b + (n - 1) * d, -d
    if d == 0:
        return n * triangular(b)
    skip = max(0, 1 + (-b) // d)
    n -= skip
    b += skip * d
    if n <= 0:
        return 0
    return (
        n * triangular(b)
        + n * (n - 1) // 2 * (triangular(b + d) - triangular(b))
        + n * (n - 1) * (n - 2) // 6 * d * d
    )


def layer(m, W, V, c, M):
    """Sum exact(m+y-M,W,M,c,y) for 1 <= y <= W and 0 <= m+y-M <= V."""
    Y = min(W, V + M - m)
    w = W - M
    total = 0
    for r in range(min(c, w, (Y - 1) // 4) + 1):
        for z in range(3 * r, Y):
            # z = j+2a+3r, u = a+r. The right endpoint is exclusive.
            end = min((z - r) // 2, w + c - r) + 1
            ell = max(0, (M - z + 3) // 4, (M - c - z + r + 2) // 3)
            base = Y - z + r - max(z, M - m + ell - 1)

            def cap(u, z=z, r=r, ell=ell):
                s = min(w, u)
                beta = max(0, z - w - c - s, (z - w - r - s + 1) // 2)
                return W - 2 * z + s + r + 1 - ell - beta

            cuts = sorted(
                {r, end} | {k for k in (w, z - w - r, z - w - 2 * c + r) if r < k < end}
            )
            for lo, hi in itertools.pairwise(cuts):
                for first in range(lo, min(lo + 2, hi)):
                    n = (hi - first + 1) // 2
                    D = cap(first)
                    d = cap(first + 2) - D if n > 1 else 0
                    # D is nondecreasing on this parity class. Drop D <= 0.
                    if D <= 0:
                        if d == 0:
                            continue
                        skip = 1 + (-D) // d
                        if skip >= n:
                            continue
                        n -= skip
                        D += skip * d
                        first += 2 * skip
                    total += progression(base + first, 2, n) - progression(
                        base + first - D, 2 - d, n
                    )
    return total
