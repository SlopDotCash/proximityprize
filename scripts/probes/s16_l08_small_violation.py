#!/usr/bin/env python3
"""s16_l08_small_violation.py -- smallest fields where constant-one `DCEnergyBound mu_n r` fails.

For n = 2^m and every prime p == 1 (mod n) below a bound, computes the exact energies
E_r(p) = sum_c rep_r(c)^2 (rep_r = r-fold additive convolution of the indicator of mu_n, Python
integers, no overflow) for all depths r up to the first depth where (2r-1)!! >= n^r (beyond it
the bound is a theorem, `_G81DeepRungDCRecovery.dcEnergyBound_of_doubleFactorial_ge`), and lists
the depths with  p E_r - n^(2r) > p (2r-1)!! n^r.

Usage: python3 s16_l08_small_violation.py [--pmax 4000] [--nmax 32]
"""
import argparse


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def dfact(r):
    out = 1
    for k in range(1, 2 * r, 2):
        out *= k
    return out


def subgroup(n, p):
    for h in range(2, p):
        g = pow(h, (p - 1) // n, p)
        if pow(g, n // 2, p) == p - 1:
            return [pow(g, i, p) for i in range(n)]
    raise ValueError


def violated_depths(n, p):
    G = subgroup(n, p)
    rep = [0] * p
    rep[0] = 1
    out = []
    r = 0
    while True:
        r += 1
        if dfact(r) >= n ** r:
            return out, r
        new = [0] * p
        for c, m in enumerate(rep):
            if m:
                for x in G:
                    new[(c + x) % p] += m
        rep = new
        E = sum(m * m for m in rep)
        if p * E - n ** (2 * r) > p * dfact(r) * n ** r:
            out.append((r, E))


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so a repeated option silently
    re-aims the run at the second value and drops the first. Each
    such option names one value, so a second spelling is ambiguous,
    not an override. Seen options are tracked on the parser, not the
    namespace, so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--pmax", action=_SingleValueAction, type=int, default=4000)
    ap.add_argument("--nmax", action=_SingleValueAction, type=int, default=32)
    a = ap.parse_args()
    n = 2
    while n <= a.nmax:
        cnt = bad = 0
        first = None
        seal = None
        p = n + 1
        while p < a.pmax:
            if is_prime(p):
                cnt += 1
                v, seal = violated_depths(n, p)
                if v:
                    bad += 1
                    if first is None:
                        first = (p, v)
                    if bad <= 6:
                        print("n=%d p=%d violated depths %s E_r at the first: %d" % (n, p, [r for r, _ in v], v[0][1]))
            p += n
        print("# n=%d: %d primes p == 1 (mod n) below %d, all depths r < %s checked, %d primes with a violation%s"
              % (n, cnt, a.pmax, seal, bad, "" if first is None else ", first p=%d" % first[0]))
        n *= 2


if __name__ == "__main__":
    main()
