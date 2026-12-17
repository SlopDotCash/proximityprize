"""Arithmetic after the existing two-pole census and derivative separation."""

from math import gcd, isqrt


def palette(n, e):
    loss = 255556469576164972033678296527056
    return (3 * n - e - 2 * loss + 511) // 512


def check(M):
    for a, l in [(65497, 240), (118897, 238)]:
        p = (a << l) + 1
        assert all(a % i for i in range(2, isqrt(a) + 1))
        assert pow(3, p - 1, p) == 1
        assert all(gcd(pow(3, (p - 1) // q, p) - 1, p) == 1 for q in (2, a))
        B = p // 2**128
        m = 2**22
        r = B // M + 1
        gain = m // r
        assert r * M > B and r * gain <= m and (2 * r - 1) * M * M < p
        print(
            a,
            "palette",
            M,
            "shifts",
            r,
            "gain",
            gain,
            "failure by",
            124 * m + 1 - gain,
            "surplus",
            r * M - B,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    M = palette(
        23125839625857636375866681264198123520, 23224916803846013329711220740532994048
    )
    assert M == 90140802657788561460829600967711568
    check(M)
