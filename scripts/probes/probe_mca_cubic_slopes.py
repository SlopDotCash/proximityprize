"""Check the interpolation, division and recovery counts for cubic predictions."""

from dataclasses import dataclass
from fractions import Fraction
from math import comb

N = 1 << 30
D = N // 2 - 1
A = 553600000
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128


@dataclass(frozen=True)
class Profile:
    nu: int
    cut: int
    w: int
    v: int
    h: int

    def degree(self):
        return 3 * self.h * (self.w + 1) ** 2 * (2 * self.v - self.w - 1)

    def counts(self):
        # Range of scaled exponents at the input for fixed b_1,b_2.
        cols = height = cost = 0
        for k in range(5 * self.w // 12 + 1):
            for j in range(min(self.v - k, (5 * self.w - 12 * k) // 5) + 1):
                t = j + k
                F = self.h + 1 - t
                m = self.v - t + 1
                count = m * F - comb(m, 2)
                cols += count
                height += t * count + F * comb(m, 2) - m * (m - 1) * (2 * m - 1) // 6
                # Sum (F-i)(cut+k-i) over exponent i of U_0
                L = self.cut + k
                u = min(m, L)
                cost += (
                    u * F * L - (F + L) * comb(u, 2) + u * (u - 1) * (2 * u - 1) // 6
                )
        # Sum the output by l=i+2j, then u=r+l.
        bill = 0
        for u in range(self.cut, self.nu):
            q = 3 * ((self.nu - u + 2) // 3)
            for l in range(u - self.cut + 1):
                cnt = l // 2 + 1
                bill += q * ((self.h + 1 - l) * cnt + comb(cnt, 2)) - cnt * comb(q, 2)
        return cols, height, cost, bill

    def check(self, A):
        assert self.v >= self.nu - self.cut + 2 and self.h >= self.v >= self.w + 1
        assert D * self.v < self.nu * A
        C, J, R, S = self.counts()
        margin = self.nu * A * C - D * J - N * (R + S)
        print(self, C, J, R, S, margin, self.degree())
        return margin


primary = Profile(400, 119, 244, 412, 32000)
auxiliary = Profile(3000, 894, 1830, 3093, 180000)


def check():
    margin = primary.check(A)
    sigma = auxiliary.check(A)
    assert margin > 0
    H, V, W = auxiliary.h, auxiliary.v, auxiliary.w
    c = 6578
    assert (H + 1) * (V + 1) * (5 * W + 17) ** 2 < 25 * c**4
    gamma = 2 * A - D

    def room(b):
        return 24 * sigma - 5 * gamma * sum(
            (c - j * b) ** 4 for j in range(1, c // b + 1)
        )

    limit = 191
    assert c // limit == 34
    assert room(limit) == 144049915562848219974187
    print("division surplus after multiplying by 24", room(limit))
    assert margin == 700900346533099628 and sigma == 1429245847576824416257198
    theta = Fraction(2 * (D + 1) * N, A)
    assert P > max(D, primary.h) and theta > max(N - A + 1, primary.v)
    assert primary.degree() == 3336429600000 and auxiliary.degree() == 7884217703700000
    assert (
        primary.v <= auxiliary.v
        and primary.h <= auxiliary.h
        and primary.w <= auxiliary.w
    )
    # The actual weighted index can be nonintegral. Test the two estimates for it.
    assert 6 * primary.h * primary.v * 121 < 8 * limit**4
    assert 3 * Fraction(11, 10) ** 2 * Fraction(11, 5) < 8
    E = 8 * limit**4
    M = (
        4 * primary.h
        + ((primary.v + 3) * primary.degree() + auxiliary.degree()) * theta**2
        + E * theta**3
    )
    assert int(M) == 96209052464302725112055512784989497551
    assert 8 * M < 5 * B
    print("upper bound", int(M))
    print("unpredicted hits for every remaining label", 132 * (1 << 22) + 2451 - A + 1)


if __name__ == "__main__":
    assert __debug__
    check()
