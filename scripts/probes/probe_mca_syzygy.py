"""Exact bounds for the locator multiplication kernel."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N, P = 2**30, 2**128
Q = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def ceil(a, b):
    return -(-a // b)


def tests(n, k, t, q):
    ell = t - k
    d = k - 1
    h = t - d
    R = q // P + 1
    assert R < q and R * (R - 1) // 2 < q

    def cap(r):
        M = 1
        for j in range(1, (n - k + r) // ell):
            x = j * ell - r
            M = (
                min(1 + ceil(t * M, h), M + ceil(t * M, x))
                if x > 0
                else 1 + ceil(t * M, h)
            )
        return M

    lo, hi = -1, 128 * ell
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if cap(mid) < R:
            lo = mid
        else:
            hi = mid
    assert cap(hi - 1) < R <= cap(hi)
    v = 0
    M = 1
    assert d * n > t * t
    while R * ((d * n - t * t) * M + n * h) < 2 * n * (q - n):
        last = M
        M = 1 + ceil(t * M, h)
        v += 1
    print(
        "t",
        t,
        "syzygy dimension",
        hi,
        "independent bound",
        cap(0),
        "support",
        v,
        "last cap",
        last,
    )
    return hi, v


for rate, t in [(2, 553650416), (4, 281018368), (8, 146800640), (16, 73400320)]:
    assert (
        tests(N, N // rate, t, Q)
        == {
            2: (221257129, 21),
            4: (167491052, 23),
            8: (286888644, 29),
            16: (121763804, 30),
        }[rate]
    )
