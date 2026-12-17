"""Exact checks for the joint moment argument at the BLS predecessor."""

from math import comb

K = 2**29
A = 553650580
J = A - K
E = 2 * K - A
M = 154095187621958656428822154526901524486


def cap(b, quartic):
    if b < 4:
        return comb(K - 1 + b, b)
    if quartic:
        return sum(comb(b + 9 - j, 9) for j in range(4))
    return 0


def check(s, threshold, quartic):
    losses = E // (threshold - 1)
    assert 0 <= losses < s <= J and 2200 < threshold
    light = 2770 + threshold
    sample = (2 * M + E) // (E + 1)
    assert M * E**2770 < (K + 1) ** 2770
    assert sample * (E + losses) ** 2200 < K**2200
    stop = light if quartic else 3
    w = (E + s) * sum((light - b + 1) * cap(b, quartic) for b in range(stop + 1))
    v = (E + s) * sum(cap(b, quartic) for b in range(2201))
    assert v < sample * (s - losses)
    assert w * (s - losses) + v * s * (E + 1) < M * s * (s - losses)
    print("shift window", s, "losses", losses, "residual rank cap", w, "line rank cap", v)


def main():
    assert __debug__
    assert sum(comb(13 - i, 4 - i) for i in range(4)) == cap(4, True) == 1000
    assert J - 50000 + 5 == 16729673
    check(6000000, 3000, True)
    check(50000, 1000000, False)


if __name__ == "__main__":
    main()
