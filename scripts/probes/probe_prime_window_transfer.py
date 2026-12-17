"""Check rational inequalities for prime windows, padded MCA and line/list bounds, without estimating primes."""

import argparse
from fractions import Fraction
from math import comb


def envelope() -> Fraction:
    """Normalize the six terms in Ernvall-Hytönen–Palojärvi by sqrt(x) log²(x)."""
    # Write L = log x. We use log q <= L, L >= 20, pi > 3, sqrt(x) >= 1
    # and log log q <= sqrt(x). Only the two large-q cases of R1 occur.
    L = 20
    f = Fraction
    remainder = max(f("1.858"), f("0.297") + f("0.603"))
    return sum((
        f(1, 24) + f(1, 18),
        f("0.184") + f("8.250") / L,
        f("5.314") / L + f("124.318") / L**2,
        f("5.048") / L + f("109.573") / L**2 + f("725.316") / L**3,
        f("2.015") + f("0.5") / L,
        remainder + f("3.679") / L + f("104.626") / L**2,
    ))


def require(condition: bool, detail: str) -> None:
    """Retain the arithmetic checks when Python is run with -O."""
    if not condition:
        raise ArithmeticError(detail)


def padded_counts() -> tuple[int, ...]:
    """Verify the largest dyadic field size certified by each quotient count."""
    n = 2**30
    failures = []
    require(64 * (2**116 + 1) + 2 * 256 < 2 * 2**128, "uniform collision margin")
    rows = ((2, 64, 181), (4, 128, 223), (8, 128, 192), (16, 256, 210),
            (2, 128, 244), (4, 64, 173), (16, 128, 168))
    for rate, h, exponent in rows:
        q = 2**exponent
        budget = q // 2**128
        j, m = h // rate, n // h
        t = j + 2
        count = (comb(h, t) - 1) // h
        max_budget = ((count + 1) * (h - t) - 1) // h
        require(0 < j <= 64 and t < h <= 256 and h & (h - 1) == 0, "smooth quotient")
        require(budget <= 2**116 and n == m * h, "uniform budget and fibers")
        require(j * m == n // rate, "quotient dimension")
        require(j * m + 1 < t * m, "degree-cap dimension")
        require(h * count < comb(h, t) <= h * (count + 1), "common product count")
        require(budget <= max_budget < 2 * budget, "reserve fiber and next dyadic cutoff")
        require(h * budget < (count + 1) * (h - t), "strict reserve inequality")
        require(j * comb(budget + 1, 2) < q - h, "off-domain collision budget")
        failures.append(n - t * m - (m - 1))
        require(n - (t + 1) * m == failures[-1] - 1, "full reserved fiber")
        print(f"Rate 1/{rate}, field size at most 2^{exponent}, maximum reserve budget {max_budget}")
    return tuple(failures)


def line_list_quotients() -> tuple[tuple[int, ...], ...]:
    """Find the first dyadic quotient meeting each uniform 256-bit count test."""
    n, q = 2**30, 2**256
    for s, r in ((131, 1), (259, 2)):
        require(comb(2*s - 2, s - 1) <= q**r < comb(2*s, s), "central cutoff")
    rows = []
    for d in (2, 4, 8, 16):
        k = n // d
        for target in (q, (q - 1)**2 + 1):
            for i in range(1, 12):
                h = 1 << i
                b = n // h
                j = (k + b - 1) // b
                count = comb(h, j + 1)
                if count < target:
                    continue
                require(j*b == k and h*b == n and j + 1 <= h, "exact quota")
                bits = count.bit_length() - 1
                exponent = bits*b // 256 - b
                require(2**bits < count and 256*(exponent + b) <= bits*b, "list exponent")
                if target == q:
                    require(2*count > count + q - 1, "majority")
                else:
                    require(count > q**2, "all challenges")
                rows.append((d, h, j, b, bits, n - k - b, exponent))
                break
            else:
                raise ArithmeticError(f"no qualifying quotient for d={d}, target={target}")
    misses = q**2 // comb(512, 257)
    require(misses == 28, "half-rate missing challenges")
    require(comb(1024, 131) > 2**560, "d >= 4 full error")
    require(comb(1056, 263) > q**3 and comb(2112, 263) > q**4, "list blocks")
    for c, h, scale, power in ((259, 512, 128, 1), (515, 1024, 256, 3)):
        require(h <= 2*c and 2*scale <= c and h & (h - 1) == 0, "rounding")
        require(comb(h, scale - 1) > (q if power == 1 else q**2), "circuit count")
        require(comb(2*c, c - 1) > q**(power + 1) > comb(2*c - 2, c - 2), "block count")
    require(comb(1024, 127) > q**2, "smaller quotient for d >= 4")
    require(comb(1024, 255) > q**3 and comb(2048, 255) > q**4, "smaller blocks")
    return tuple(rows)


def pivot_quotients() -> tuple[tuple[int, ...], ...]:
    """Check simultaneous translates and the sharp common pivot count for these rows."""
    n, q = 2**30, 2**256
    r = 18
    # At h=512 and j=64 the sufficient test just fails with 17 pivots.
    require(comb(494, 64)**r > q**(r+1), "worst pivot count")
    require(all(comb(512-t, 64)**t <= q**(t+1) for t in range(1, r)),
            "minimal common pivot count for this test")
    rows = []
    for d, expected in ((2, 534773760), (4, 803209216), (8, 937426944), (16, 1005584384)):
        # n/k = d and n/(n-k) <= 2. Round the least legal h up to a power of two.
        minimum = max(512, 64*d, 82*2)
        h = 1 << (minimum - 1).bit_length()
        m, k = n // h, n // d
        j = (k + m - 1) // m
        require(m*h == n and j*m == k and 64 <= j <= h-82, "smooth pivot quotient")
        N = comb(h-r, j)
        require(N >= comb(494, 64) and q**(r+1) < N**r, "full pivot coverage")
        errors = n - (j + 1)*m
        require(errors == expected, "pivot error count")
        rows.append((d, h, j, N.bit_length() - 1, errors))
    return tuple(rows)


def verify() -> None:
    q = 2**30
    low = q**6
    high = 2 * low
    supply = 2**144
    # The log bounds use 0.69 < log 2 < 0.694.
    require(30 * 69 > 20 * 100 and 181 * 694 < 126 * 1000, "logarithm range")
    require(30 * 694 < 21 * 1000 and high < (2**91)**2, "upper square root and modulus logarithm")
    require(envelope() < 512, "psi envelope")
    require((512 + 2) * 2**91 * 126**2 < 2**116, "theta endpoint error")
    lee = Fraction(126, 24) + Fraction(21, 6) + Fraction("5.66833")
    require(lee < 16 and 16 * 2**91 * 126 < 2**102, "Lee endpoint error")
    require(low // (q // 2) - 2 * 2**116 >= supply * 126, "splitting-prime supply")

    mu, r = 7, 18
    pairs = 2 ** (mu - 1)
    count = 2**r * comb(pairs, r)
    require(count == 944161106432643563520, "signed count")
    bad = Fraction(count**2 * mu * pairs, 180)
    require(10 * bad < supply, "exception budget")
    require(high < count * 2**128, "witness probability")
    require((r - 2) * (q >> mu) == 2**27, "degree cap")
    require(1 - Fraction(r, 2**mu) == Fraction(55, 64), "signed construction radius")
    ceilings = padded_counts()
    require(ceilings[:4] == (486539265, 780140545, 914358273, 994050049), "failure counts")
    require(ceilings[4:] == (511705089, 754974721, 981467137), "alternative quotients")
    require(Fraction(ceilings[2] - 1, q) == Fraction(109, 128), "inclusive eighth-rate radius")
    for row in line_list_quotients():
        print("Line/list (d, h, j, b, bits, errors, exponent)", row)
    for row in pivot_quotients():
        print("All challenges (d, h, j, bits, errors)", row)
    print("Padded MCA failure counts", ceilings)
    print("Normalized analytic coefficient bound", envelope())
    print("Unconditional upper bound on exceptional primes", int(bad))
    print("Good primes given either endpoint supply", supply - int(bad))
    print("All arithmetic checks passed. Only the analytic route uses a prime supply.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verify()
