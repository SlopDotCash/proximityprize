"""Check rational inequalities used in PrimeWindowTransfer, without estimating primes."""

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


def verify() -> None:
    q = 2**30
    low = q**6
    high = 2 * low
    supply = 2**144
    # The log bounds use 0.69 < log 2 < 0.694.
    assert 30 * 69 > 20 * 100 and 181 * 694 < 126 * 1000
    assert 30 * 694 < 21 * 1000 and high < (2**91)**2
    assert envelope() < 512
    assert (512 + 2) * 2**91 * 126**2 < 2**116
    lee = Fraction(126, 24) + Fraction(21, 6) + Fraction("5.66833")
    assert lee < 16 and 16 * 2**91 * 126 < 2**102
    assert low // (q // 2) - 2 * 2**116 >= supply * 126

    mu, r = 7, 18
    pairs = 2 ** (mu - 1)
    count = 2**r * comb(pairs, r)
    assert count == 944161106432643563520
    bad = Fraction(count**2 * mu * pairs, 180)
    assert 10 * bad < supply
    assert high < count * 2**128
    assert (r - 2) * (q >> mu) == 2**27
    assert 1 - Fraction(r, 2**mu) == Fraction(55, 64)
    print("Normalized analytic coefficient bound", envelope())
    print("Unconditional upper bound on exceptional primes", int(bad))
    print("Good primes given either endpoint supply", supply - int(bad))
    print("All arithmetic checks passed. The prime supply is an input.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verify()
