#!/usr/bin/env python3
"""Integer verification of the single-anchor exceptional-prime estimates."""

from fractions import Fraction
from math import comb, isqrt

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // (1 << 128)
MAX_T = 68


def square_shift(out, poly, r):
    for i, a in enumerate(poly):
        if a:
            for j, b in enumerate(poly[:len(out)-i-r]):
                if b and i+j+r < len(out):
                    out[i+j+r] += a*b


def path_energy():
    # Two trees, one orientation at each node. Difference target v.
    row = {0: [1]}
    for d in range(1, 8):
        new = {}
        for v in range(-d, d+1):
            coeff = [0]*(1+min(2*MAX_T, 2*(2**d-1)))
            for x in (0, 1):
                for y in (0, 1):
                    square_shift(coeff, row.get(v-x+y, []), x+y)
            new[v] = coeff
        row = new
    # The isolated exponent 128 has double weight on all paths.
    plain = row[0][::2]
    extra = [row[0][2*i] + (row[0][2*i-2]+2*row[2][2*i-1] if i else 0)
             for i in range(MAX_T+1)]
    return extra, plain


def equal_sums():
    # Translation takes both colour intervals to ones starting at 1.
    coeff = [[0]*256 for _ in range(MAX_T+1)]
    coeff[0][0] = 1
    result = []
    for j in range(1,129):
        for i in range(min(j, MAX_T),0,-1):
            row, before = coeff[i], coeff[i-1]
            for s in range(256):
                row[s] += before[s-j]
        if j >= 127:
            check(all(sum(row)==comb(j,i) for i,row in enumerate(coeff)))
            result.append([max(row) for row in coeff])
    return result[::-1]


def ceil_sqrt(x):
    return isqrt(x-1)+1 if x else 0


SCALE = 10000


def bound(t, bits, energy, maximum, rms=188):
    # P = 2^bits candidate primes. All averaged energies use this denominator.
    denom = 254*SCALE << bits

    def scaled(side, i):
        m = 128-side
        num = rms*i*(m-i)*SCALE**2
        divisor = 3*m*(m-1)
        spread = ceil_sqrt((num+divisor-1)//divisor)
        mean = ((9-2*side)*i*SCALE+2*m-1)//(2*m)
        return (energy[side][i]*denom +
                comb(m,i)*maximum[side][i]*(SCALE+mean+spread))

    return Fraction(sum(ceil_sqrt(scaled(0,i)*scaled(1,t-i)) for i in range(t+1)),denom)


def check(test):
    if not test:
        raise ArithmeticError("anchor energy check failed")


def chord_variance():
    """Outward bound for sum_{j=1..128} log2(|1-exp(2 pi i j/256)|)^2."""
    scale = 1 << 64

    def trace(j):
        # Enclose scale * 2 cos(2 pi j/256) by exact half-angle recursion.
        j = min(j % 256, (-j) % 256)
        if j == 0:
            return 2*scale, 2*scale
        if j == 64:
            return 0, 0
        lo, hi = trace(2*j)
        low = isqrt((2*scale+lo)*scale)
        high = ceil_sqrt((2*scale+hi)*scale)
        return (low,high) if j < 64 else (-high,-low)

    total = 0
    for j in range(1,129):
        lo, hi = trace(j)
        check(2*scale-hi > 0)
        # Compare chord^1024 and chord^(-1024) to powers of two.
        q = (2*scale-lo)**512
        r = (2*scale-hi)**512
        s = scale**512
        k = max(0, (q-1).bit_length()-32768, 32769-r.bit_length())
        check(q <= s << k and s <= r << k)
        total += k*k
    check(total <= 188*1024**2)
    print("Sum of squared log-chords <=",total,"/ 1048576")


def main():
    chord_variance()
    energy = path_energy()
    same = equal_sums()
    for bits, products in ((28,1),(36,256)):
        small, full = [bound(t,bits,energy,same) for t in (32,33)]
        avg = products*((1<<30)*full+(1<<21)*small)
        check(avg < BUDGET)
        print(f"P=2^{bits}, floor of average bound for sizes 32,33: {int(small)}, {int(full)}. Average < {int(avg)+1}.")
    for t, bits in ((34,0),(68,70)):
        u = bound(t,bits,energy,same)
        check(u < BUDGET)
        print(f"P=2^{bits}, size {t}: floor of average per label <= {int(u)}.")


if __name__ == "__main__":
    main()
