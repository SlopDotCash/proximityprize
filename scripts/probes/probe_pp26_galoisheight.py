#!/usr/bin/env python3
"""Exact bounded-height projectivity certificates on dyadic subgroups.

Standard library only. The full census is finite computational verification,
not Lean verification. See docs/research/proximity-gap/pp26-galoisheight.md.
The named field primality results are inputs from the existing repository;
this program independently checks every root order and every auxiliary prime.
"""

import argparse
import json
from itertools import combinations
from math import comb, gcd, isqrt

if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of verification.")

FIELDS = {
    "p1": 2**30 * (2**128 + 192) + 1,
    "p2": 2**30 * (2**129 + 13) + 1,
    "bls": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}
R = 216
A = 2 * R**2
DET_BOUND = 2 * A**2
HEIGHT = DET_BOUND**2
# Each divisor is independently verified prime by exhaustive trial division.
# A reduced cross-ratio numerator containing it cannot be a divisor of a
# product of two determinants of absolute value at most DET_BOUND.
LARGE_PRIME_CERTIFICATES = (1534191137513, 379619301653)


def prime_by_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def reconstruct(x, p, bound):
    """The unique reduced a/b, |a|, b <= bound, a == x*b mod p, if any.

    Requires 2*bound**2 < p. Extended Euclid scans the convergents of x/p.
    Every possible bounded solution is a convergent by Legendre's criterion.
    At the first remainder <= bound, subsequent denominator magnitudes only
    increase. The rejected next case is therefore impossible, not sampled.
    """
    assert 0 <= x < p and 2 * bound**2 < p
    r0, r1, t0, t1 = p, x, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
    if r1 == 0:
        return (0, 1) if x == 0 else None
    if abs(t1) > bound or gcd(r1, t1) != 1:
        return None
    a, b = (r1, t1) if t1 > 0 else (-r1, -t1)
    assert abs(a) <= bound and 0 < b <= bound
    assert (a - x * b) % p == 0
    return a, b


def gap_orbit(t):
    rev = t[::-1]
    return {u[j:] + u[:j] for u in (t, rev) for j in range(4)}


def gap_representatives(m):
    """One representative of every four-subset modulo rotation and inversion.

    Four positive circular gaps sum to m. Their dihedral orbit accounts for
    exactly m*len(orbit)/4 physical four-subsets. No odd Galois multiplier is
    quotiented out here: it need not preserve finite-field rational height.
    """
    for a in range(1, m // 4 + 1):
        for b in range(a, m - 3 * a + 1):
            for c in range(a, m - 2 * a - b + 1):
                d = m - a - b - c
                t = (a, b, c, d)
                orb = gap_orbit(t)
                if t == min(orb):
                    assert m * len(orb) % 4 == 0
                    yield t, m * len(orb) // 4


def primitive_root(p, m):
    assert m >= 4 and m & (m - 1) == 0 and (p - 1) % m == 0
    for base in range(2, p):
        z = pow(base, (p - 1) // m, p)
        if pow(z, m // 2, p) == p - 1:
            assert pow(z, m, p) == 1
            return z
    raise AssertionError("No root of the required order")


def cr_direct(points, p):
    a, b, c, d = points
    return (a - c) * (b - d) * pow((a - d) * (b - c) % p, -1, p) % p


def certify_large_primes():
    for q in LARGE_PRIME_CERTIFICATES:
        assert q > DET_BOUND and prime_by_trial(q)


def census(field, m):
    p = FIELDS[field]
    assert p > 7 and 2 * HEIGHT**2 < p
    certify_large_primes()
    z = primitive_root(p, m)
    roots = [pow(z, i, p) for i in range(m)]
    assert len(set(roots)) == m
    inv = [0] + [pow((1 - roots[i]) % p, -1, p) for i in range(1, m)]
    harmonic = {p - 1, 2, (p + 1) // 2}
    classes = weight = nharmonic = 0
    filtered, unresolved = [], []
    for gaps, orbit_size in gap_representatives(m):
        a, b, c, d = gaps
        # [1,z^a;z^(a+b),z^(a+b+c)], with z^a cancelled.
        x = (1 - roots[a + b]) * (1 - roots[b + c]) * inv[a + b + c] * inv[b] % p
        classes += 1
        weight += orbit_size
        if x in harmonic:
            nharmonic += 1
            continue
        hit = reconstruct(x, p, HEIGHT)
        if hit is None:
            continue
        u, v = hit
        divisor = next((q for q in LARGE_PRIME_CERTIFICATES if u % q == 0 or v % q == 0), None)
        record = {
            "gaps": gaps,
            "residue": x,
            "numerator": u,
            "denominator": v,
            "large_prime": divisor,
        }
        # Independent direct check of every exceptional height record.
        pts = [roots[i] for i in (0, a, a + b, a + b + c)]
        assert cr_direct(pts, p) == x and (u - x * v) % p == 0
        (filtered if divisor else unresolved).append(record)
    assert weight == comb(m, 4)
    out = {
        "field": field,
        "p": p,
        "order": m,
        "root": z,
        "coefficient_bound": A,
        "determinant_bound": DET_BOUND,
        "rational_height_bound": HEIGHT,
        "gap_classes": classes,
        "covered_four_subsets": weight,
        "harmonic_classes": nharmonic,
        "filtered_height_records": filtered,
        "unresolved_height_records": unresolved,
        "passed": not unresolved,
    }
    print(json.dumps(out, sort_keys=True), flush=True)
    return not unresolved


def ceil_log2(n):
    assert n > 0
    return (n - 1).bit_length()


def exceptional_prime_bound(m, bits=254):
    """Written union bound: primes >=2**bits splitting mu_m.

    Counts nonzero norm polynomials only. Every relevant bad prime divides
    the norm twice. Translation, conductor descent and odd Galois scaling
    give at most (t-1)*d**(t-2) representatives at conductor d for t roots.
    This is an upper bound on the NUMBER of exceptions, not a membership
    certificate for any particular prime, nor a density estimate for primes.
    """
    assert m >= 4 and m & (m - 1) == 0 and 2**bits > max(7, 2 * HEIGHT**2)
    ds = [2**j for j in range(2, m.bit_length())]
    cross = sum(
        3 * d * d * (2 * HEIGHT + 1) * HEIGHT * (d * ceil_log2(8 * HEIGHT) // (4 * bits))
        for d in ds
    )
    locator = sum(
        comb(4, q)
        * (3 * q - 1)
        * d ** (3 * q - 2)
        * (d * ceil_log2({3: 54, 4: 216}[q]) // (4 * bits))
        for q in (3, 4)
        for d in ds
    )
    return {
        "order": m,
        "prime_lower_bits": bits,
        "cross_ratio_exceptions_at_most": cross,
        "locator_rank_exceptions_at_most": locator,
        "total_exceptions_at_most": cross + locator,
        "strict_total_power_of_two_bound": (cross + locator).bit_length(),
    }


def normalized_subset_gaps(t, m):
    t = sorted(t)
    gaps = tuple(t[i + 1] - t[i] for i in range(3)) + (m + t[0] - t[3],)
    return min(gap_orbit(gaps))


def self_test():
    # Complete comparison with a deliberately different brute-force algorithm.
    rr_cases = 0
    for p in (11, 17, 29, 41, 101, 257):
        for bound in range(1, min(11, isqrt((p - 1) // 2) + 1)):
            if 2 * bound**2 >= p:
                continue
            brute = {}
            for a in range(-bound, bound + 1):
                for b in range(1, bound + 1):
                    if gcd(a, b) == 1:
                        x = a * pow(b, -1, p) % p
                        assert x not in brute or brute[x] == (a, b)
                        brute[x] = (a, b)
            for x in range(p):
                assert reconstruct(x, p, bound) == brute.get(x)
                rr_cases += 1
    for m in (4, 8, 12, 16, 20):
        expected = {}
        for t in combinations(range(m), 4):
            g = normalized_subset_gaps(t, m)
            expected[g] = expected.get(g, 0) + 1
        actual = dict(gap_representatives(m))
        assert actual == expected and sum(actual.values()) == comb(m, 4)
    # Formula and primitive-root checks in both small and production fields.
    for p, m in ((97, 16), (FIELDS["p1"], 16), (FIELDS["p2"], 16), (FIELDS["bls"], 16)):
        z = primitive_root(p, m)
        roots = [pow(z, i, p) for i in range(m)]
        for gaps, _ in gap_representatives(m):
            a, b, c, _ = gaps
            x = (
                (1 - roots[a + b])
                * (1 - roots[b + c])
                * pow((1 - roots[a + b + c]) * (1 - roots[b]) % p, -1, p)
                % p
            )
            assert x == cr_direct([roots[i] for i in (0, a, a + b, a + b + c)], p)
    # There cannot be five points whose every four-subset is harmonic.
    # Normalize three to infinity, zero and one. Potential remaining points
    # are -1, 1/2 and 2; each pair fails an explicit four-point test.
    from fractions import Fraction

    h = {Fraction(-1), Fraction(1, 2), Fraction(2)}
    for a, b in combinations(sorted(h), 2):
        assert b / a not in h or (b - 1) / (a - 1) not in h

    # Exact power-basis check of the rational cross-ratio classification.
    def difference_product(m, a, b, c, d):
        out = [0] * (m // 2)
        for e, sign in ((a + b, 1), (a + d, -1), (c + b, -1), (c + d, 1)):
            e %= m
            out[e % (m // 2)] += sign * (1 if e < m // 2 else -1)
        assert set(map(abs, out)) <= {0, 1, 2, 4}
        return out

    rational_cases = 0
    for m in (4, 8, 16, 32):
        for a, b, c, d in combinations(range(m), 4):
            num = difference_product(m, a, b, c, d)
            den = difference_product(m, a, b, d, c)
            j = next(j for j, v in enumerate(den) if v)
            q = Fraction(num[j], den[j])
            if all(Fraction(u) == q * v for u, v in zip(num, den)):
                assert q in h
                rational_cases += 1
    # The four-point cap is sharp on every named field already at height one.
    for p in FIELDS.values():
        i = primitive_root(p, 4)
        images = {
            (u + i * v) * pow((u - i * v) % p, -1, p) % p
            for u, v in ((1, 0), (0, 1), (1, 1), (1, -1))
        }
        assert images == {1, p - 1, i, (-i) % p}
    certify_large_primes()
    assert R == 24 * 9 and A == 93312 and DET_BOUND == 17414258688
    assert HEIGHT == 303256405652583481344
    for p in FIELDS.values():
        assert 2 * HEIGHT**2 < p
    bound = exceptional_prime_bound(2**14)
    assert bound["total_exceptions_at_most"] < 2**178
    # Exact production-size comparison, conditional only on the proved
    # exceptional-prime exclusions when it is used as a list theorem.
    n = 2**30
    k = n // 2
    m = 2**19
    eta = Fraction(m * (n - k - 4), n) - 4
    ratio = (
        Fraction(n * (k + 1), (n - k) * comb(k + 5, 5))
        + Fraction(30 * m * (n - k - 1) * (n - k - 2) * (n - k - 3), (k + 1) * (k + 2) * (k + 3))
        / eta**3
    )
    packing = Fraction(n * (k + 1), (n - k) * comb(k + 2, 2))
    assert ratio < Fraction(1, 2**30) and ratio < packing / 8
    assert exceptional_prime_bound(m)["total_exceptions_at_most"] < 2**206
    # Old all-short-sums cutoff excludes even M=4 at s=3 for every named p.
    old_a = 6 * R**3
    old_h = 720 * old_a**6
    assert all(p < old_h**2 for p in FIELDS.values())
    # The separate reciprocal locator cutoff still permits M=64 or M=128.
    assert R**16 < FIELDS["p1"] and R**16 < FIELDS["p2"]
    assert R**32 < FIELDS["bls"]
    print(
        json.dumps(
            {
                "self_test": "passed",
                "rational_reconstruction_cases": rr_cases,
                "rational_cyclotomic_quadruples": rational_cases,
                "auxiliary_primes_verified": LARGE_PRIME_CERTIFICATES,
            },
            sort_keys=True,
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--census", action="store_true")
    parser.add_argument("--bounds", action="store_true")
    parser.add_argument("--field", choices=(*FIELDS, "all"), default="all")
    parser.add_argument("--order", type=int, default=512)
    args = parser.parse_args()
    if args.self_test or not (args.census or args.bounds):
        self_test()
    if args.bounds:
        for m in (64, 128, 256, 512, 4096, 16384, 65536, 2**19):
            print(json.dumps(exceptional_prime_bound(m), sort_keys=True))
    if args.census:
        fields = list(FIELDS) if args.field == "all" else [args.field]
        passed = True
        for f in fields:
            passed = census(f, args.order) and passed
        if not passed:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
