#!/usr/bin/env python3
"""Outward integer and rational bounds for the uniform 256th-root argument."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, prod

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS >> 128
SCALE = 1 << 64
LOG2_HI = Q(693148, 10**6)
PRICE = Q(276, 100)
MOMENT = Q(7716, 10000)
FREQ = (0, 1, 2, 4, 8, 16, 32, 64, 128)
# Positive generating parameters in units of 1/2000. One per frequency class.
RADII = {
    13: (416, 622, 670, 641, 653, 731, 683, 674, 484),
    14: (417, 641, 673, 696, 654, 731, 710, 749, 484),
    15: (417, 646, 673, 697, 655, 731, 738, 813, 496),
    16: (417, 662, 710, 701, 675, 754, 768, 870, 565),
    17: (417, 667, 721, 702, 675, 755, 799, 900, 639),
}


def check(cond):
    if not cond:
        raise ArithmeticError("uniform anchor certificate failed")


def up(x):
    return -(-x.numerator // x.denominator)


def sqrt_lo(x):
    return Q(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def sqrt_hi(x):
    return sqrt_lo(x) + Q(1, SCALE)


@lru_cache(None)
def cosine(j):
    """Integer bounds on SCALE * 2 cos(2 pi j / 512)."""
    j = min(j % 512, -j % 512)
    if j == 0:
        return 2*SCALE, 2*SCALE
    if j == 128:
        return 0, 0
    lo, hi = cosine(2*j)
    low = isqrt((2*SCALE+lo)*SCALE)
    high = isqrt((2*SCALE+hi)*SCALE) + 1
    return (low, high) if j < 128 else (-high, -low)


def log_unit(x):
    """Rational enclosure on [1,2] by the atanh series and a geometric tail."""
    check(1 <= x <= 2)
    u = (x-1)/(x+1)
    s = 2*sum(u**j/j for j in range(1, 26, 2))
    return s, s + 2*u**27/(27*(1-u*u))


def log_interval(x):
    shift = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**shift:
        shift -= 1
    a, b = log_unit(x / Q(2)**shift)
    l, h = log_unit(Q(2))
    return a + min(shift*l, shift*h), b + max(shift*l, shift*h)


@lru_cache(None)
def square_bound(j):
    lo, hi = cosine(2*j)
    left = log_interval(Q(2*SCALE-hi, SCALE))[0]
    right = log_interval(Q(2*SCALE-lo, SCALE))[1]
    return Q(up(max(left**2, right**2)*SCALE/4), SCALE)


def moments():
    check(log_unit(Q(2))[1] < LOG2_HI)
    check(log_interval(Q(BLS))[0] > 64*PRICE)
    z = Q(7, 1000)
    for step in (1, 2, 4, 8):
        s = sum(square_bound(min(i*step % 256, -i*step % 256))
                for i in range(1, 128, 2))/64
        v = (1+z)*s + (1+1/z)*((step-1)*LOG2_HI/128)**2
        check(v < MOMENT)
        print("valuation weight", step, "augmented second moment <", up(10**6*v), "/ 10^6")


def independence():
    # Multiplicative relations among positive complex chords can first
    # be tested on all Galois conjugates modulo a small split prime.
    p, z = 15361, 5332
    check(all(p % i for i in range(2, isqrt(p)+1)))
    check(pow(z, 128, p) == p-1)
    logs = {pow(7, i, p): i % 3 for i in range(p-1)}
    check(len(logs) == p-1 and (p-1) % 3 == 0)
    odd = range(1, 128, 2)
    matrix = [[logs[(2-pow(z, i*j, p)-pow(z, -i*j, p)) % p]
               for j in odd] for i in odd]
    for i in range(64):
        pivot = next(k for k in range(i, 64) if matrix[k][i])
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        for k in range(i+1, 64):
            c = matrix[k][i]*matrix[i][i] % 3
            matrix[k] = [(x-c*y) % 3 for x, y in zip(matrix[k], matrix[i])]
    check(all(matrix[i][i] for i in range(64)))
    print("Conjugate chord matrix rank 64 modulo three")


def regular(leaf, freq, radius):
    """Round the four levels up, starting at the leaf, on a fixed-point grid."""
    a = [SCALE]
    for level in range(4):
        w = max(map(abs, cosine(freq*(128+(leaf << level)))))
        b = [0]*(len(a)+2)
        for i, v in enumerate(a):
            b[i] += v*v
            b[i+1] += (v*v*w*radius + SCALE*2000-1)//(SCALE*2000)
            b[i+2] += (v*v*radius**2 + 2000**2-1)//2000**2
        a = [(v+SCALE-1)//SCALE for v in b]
    return max(a)


def exact_cap(r):
    masses = []
    for f, radius in zip(FREQ, RADII[r]):
        m = prod(regular(i, f, radius) for i in range(1, 128, 2))
        # Three integer square roots give a lower bound on the eighth root.
        root = isqrt(isqrt(isqrt(m))) + 1
        check(root**8 >= m)
        masses.append(up(Q(root, SCALE**8)*Q(2000, radius)**r))
    cap = sum((128//f if f else 1)*m for f, m in zip(FREQ, masses))//256
    print("r =", r, "frequency ceilings", masses, "cap", cap)
    return cap


def bound(t, caps):
    constant = LOG2_HI-sum(Q(1, j*2**j) for j in range(1, 6))
    cost = sum(Q(2**j-1, j*2**j) for j in range(1, 6))
    check(constant < Q(4607, 10**6) and cost < Q(1595, 1000))
    total = 0
    for e in range(16):
        n = t-e
        r = 17 if n >= 30 else 16 if n >= 26 else 15 if n >= 23 else 14 if n >= 20 else 13
        c = n-r
        gini = n*sqrt_hi(MOMENT/3)/(1+sqrt_lo(Q(c*(n-1), r)))
        theta = (PRICE-gini-constant)/(PRICE+cost)
        check(theta > 0)
        total += comb(15, e)*comb(240, c)*caps[r]//(comb(n, r)*theta)
    print("U", t, "<=", total)
    return total


def main():
    moments()
    independence()
    caps = {r: exact_cap(r) for r in RADII}
    u32, u33 = [bound(t, caps) for t in (32, 33)]
    check(u32 <= 501*10**24 and u33 <= 2800*10**24)
    charge = (u33+255*u32) << 30
    check(1000*charge < 906*BUDGET)
    print("List cap", charge, "out of", BUDGET)


if __name__ == "__main__":
    main()
