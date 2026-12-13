"""Integer checks for mca-surface-sections.md. Run with assertions enabled."""

from math import comb

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
N = 2**30
D = N // 2 - 1
A = 132 * 2**22 + 2451
CAP = 775681


def first_bound(a, b):
    if b == 0:
        return a <= B
    if P <= 2 * b * max(1, a, D * b * (a + 1) * (b + 1)):
        return False
    residue = B - b * (N + 192) - (192 + 4 * (b - 1) * b) * a
    return residue >= 0 and residue**2 >= b * (4 * (b - 1) * a) ** 2


def second_bound(a, b):
    # Surface rows (5), taking total degree a+b
    b = max(b, 2)
    return (
        P > 4 * b * (b - 1) * D
        and b * (N - A + 1) + (a + b) * max(64, 10 * (b - 1)) <= B
    )


def layers(h, criterion):
    def eligible(b):
        c = comb(h + b - 1, b - 1)
        a = CAP * c - h * comb(h + b - 1, b - 2) if b >= 2 else CAP
        return criterion(a, c)

    lo, hi = 1, CAP + 1
    assert eligible(lo)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if eligible(mid):
            lo = mid
        else:
            hi = mid
    return lo


def main():
    assert __debug__
    assert 3 * N < 192 * (A - D) and N - D < 32 * (A - D)
    a, b, h = 10**30, 6168, 79
    assert first_bound(a, b) and not first_bound(a, b + 1)
    assert (
        h * b * (N + 192) + (h * 192 + 2 * (b - 1) * (h * h + b * (2 * h + 1))) * a
        <= h * B
    )
    assert second_bound(a, 15_409_519)
    for rank in (61, 44, 30, 22, 21, 10, 5, 2, 1):
        print(rank, layers(rank, first_bound), layers(rank, second_bound))


if __name__ == "__main__":
    main()
