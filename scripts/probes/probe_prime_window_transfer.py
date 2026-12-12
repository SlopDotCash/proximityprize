"""Check rational inequalities for the prime window and four padded MCA bounds, without estimating primes."""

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
    """Check the integer margins at the largest budget in the window."""
    n, q = 2**30, 2**181
    budget, count = q // 2**128, 20_000_000_000_000_000
    failures = []
    for rate, h in zip((2, 4, 8, 16), (64, 128, 128, 256), strict=True):
        j, m = h // rate, n // h
        t = j + 2
        require(j * m == n // rate, "quotient dimension")
        require(j * m + 1 < t * m, "degree-cap dimension")
        require(h * count < comb(h, t), "common product count")
        require(h * budget < (count + 1) * (h - t), "reserve fiber")
        require(j * comb(budget + 1, 2) < q - h, "off-domain collision budget")
        failures.append(n - t * m - (m - 1))
    return tuple(failures)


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
    require(ceilings == (486539265, 780140545, 914358273, 994050049), "failure counts")
    print("Padded MCA failure counts", ceilings)
    print("Normalized analytic coefficient bound", envelope())
    print("Unconditional upper bound on exceptional primes", int(bad))
    print("Good primes given either endpoint supply", supply - int(bad))
    print("All arithmetic checks passed. Only the analytic route uses a prime supply.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verify()
