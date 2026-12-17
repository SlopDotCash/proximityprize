#!/usr/bin/env python3
"""Generate the finite certificate behind Frontier/_S16L12Order16SpectrumExactBoundary.lean.

Object.  For a prime p = 1 (mod 16) and g in F_p with g^8 = -1, the signed weight-{1,3}
spectrum map sends a datum (U, T), U a 1- or 3-subset of {0..7}, T a subset of U, to
sum_{i in T} g^i - sum_{i in U\\T} g^i  (the in-tree `sVal` on `spectrumData 8 {1,3}`).

This script recomputes, by exact integer arithmetic only:

  * the 464 coefficient vectors in {-1,0,1}^8;
  * the norm N(v - w) in Z[zeta_16] of all 107,416 unordered pairwise differences, by the
    antipodal-squaring ladder (degree 8 -> 4 -> 2 -> 1), cross-checked against the product of
    the eight conjugate values in a prime field;
  * L16 = lcm of the |N|, its prime support, and the primes = 1 (mod 16) in that support
    (the exceptional set E16);
  * for every p in E16 an explicit g with g^8 = -1 and an explicit colliding pair of data;
  * for every prime p = 1 (mod 16), p <= SCAN, the exact number of distinct spectrum values,
    confirming "464 iff p not in E16".

With --lean it prints the generated Lean certificate blocks (base-5 codes of the data vectors,
L16 in factored form, supports, witness table) consumed by the Lean file; without it prints the human-readable summary that is
recorded in _out_s16_l12_order16_lean_certificate.txt.

Stdlib only; no floats.  Usage: s16_l12_order16_lean_certificate.py [--lean]
"""
import sys
from itertools import combinations
from math import gcd

H = 8
SCAN = 20000


def signed_data(h, weights):
    """All (weight, support, positives) with the coefficient vector."""
    out = []
    for a in weights:
        for support in combinations(range(h), a):
            for size in range(a + 1):
                for positives in combinations(support, size):
                    vec = [0] * h
                    for i in support:
                        vec[i] = 1 if i in positives else -1
                    out.append((a, support, positives, tuple(vec)))
    return out


def ring_mul(left, right):
    h = len(left)
    out = [0] * h
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                k = i + j
                if k >= h:
                    out[k - h] -= a * b
                else:
                    out[k] += a * b
    return out


def cyclotomic_norm(coeffs):
    """Norm from Z[x]/(x^h + 1), h a power of two, by repeated antipodal squaring."""
    current = list(coeffs)
    while len(current) > 1:
        conj = [c if i % 2 == 0 else -c for i, c in enumerate(current)]
        product = ring_mul(current, conj)
        assert all(product[i] == 0 for i in range(1, len(product), 2))
        current = [product[2 * j] for j in range(len(current) // 2)]
    return current[0]


def octic_norm_lean(c):
    """The exact formula used by the Lean file (descend to a cubic, then the G330 quartic norm)."""
    a, b, cc, d = c[0], c[2], c[4], c[6]
    a2, b2, c2, d2 = c[1], c[3], c[5], c[7]
    d0 = a * a - 2 * b * d - cc * cc + (2 * a2 * d2 + 2 * b2 * c2)
    d1 = 2 * a * b - 2 * cc * d - (a2 * a2 - 2 * b2 * d2 - c2 * c2)
    d2_ = 2 * a * cc + b * b - d * d - (2 * a2 * b2 - 2 * c2 * d2)
    d3 = 2 * a * d + 2 * b * cc - (2 * a2 * c2 + b2 * b2 - d2 * d2)
    # G330 quarticNorm
    e0 = (d0 ** 2) ** 2
    e1 = 2 * d0 ** 2 * (d2_ ** 2 - 2 * d1 * d3) - (2 * d0 * d2_ - d1 ** 2) ** 2
    e2 = (d2_ ** 2 - 2 * d1 * d3) ** 2 - 2 * (2 * d0 * d2_ - d1 ** 2) * (-d3 ** 2)
    e3 = -(-d3 ** 2) ** 2
    return e0 - e1 + e2 - e3


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def factor(n):
    out = {}
    i = 2
    while i * i <= n:
        while n % i == 0:
            out[i] = out.get(i, 0) + 1
            n //= i
        i += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def half_root(p, h):
    """Smallest g with g^h = -1 mod p."""
    for a in range(2, p):
        g = pow(a, (p - 1) // (2 * h), p)
        if pow(g, h, p) == p - 1:
            return min(pow(g, k, p) for k in range(1, 2 * h, 2))
    raise RuntimeError("no root")


def values(p, g, data):
    pw = [pow(g, i, p) for i in range(H)]
    return [sum(c * x for c, x in zip(vec, pw)) % p for (_, _, _, vec) in data]


def fmt_finset(s):
    return "{" + ", ".join(str(i) for i in s) + "}" if s else "∅"


def main():
    lean = len(sys.argv) > 1 and sys.argv[1] == "--lean"
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and not lean):
        sys.exit("usage: s16_l12_order16_lean_certificate.py [--lean]")
    data = signed_data(H, (1, 3))
    assert len(data) == 464 and len({d[3] for d in data}) == 464
    lcm = 1
    norms = set()
    check_p = 97
    check_g = half_root(check_p, H)
    conj = [pow(check_g, k, check_p) for k in range(1, 2 * H, 2)]
    pairs = 0
    for i in range(len(data)):
        vi = data[i][3]
        for j in range(i + 1, len(data)):
            vj = data[j][3]
            diff = [x - y for x, y in zip(vi, vj)]
            n = cyclotomic_norm(diff)
            assert n == octic_norm_lean(diff)
            if pairs % 997 == 0:
                prod = 1
                for z in conj:
                    prod = prod * sum(c * pow(z, k, check_p) for k, c in enumerate(diff)) % check_p
                assert prod == n % check_p
            assert n != 0
            n = abs(n)
            norms.add(n)
            lcm = lcm * n // gcd(lcm, n)
            pairs += 1
    fac = factor(lcm)
    support = sorted(fac)
    kmax = max(fac.values())
    exceptional = [q for q in support if q % 16 == 1]
    witnesses = []
    for p in exceptional:
        g = half_root(p, H)
        vals = values(p, g, data)
        seen = {}
        found = None
        for idx, v in enumerate(vals):
            if v in seen:
                found = (seen[v], idx)
                break
            seen[v] = idx
        assert found is not None
        witnesses.append((p, g, data[found[0]], data[found[1]], len(set(vals))))
    scan = {}
    for p in range(17, SCAN + 1, 16):
        if is_prime(p):
            g = half_root(p, H)
            scan[p] = len(set(values(p, g, data)))
    bad = sorted(p for p, c in scan.items() if c != 464)
    assert bad == exceptional, (bad, exceptional)

    if not lean:
        print("order-16 weight-{1,3} spectrum: Lean certificate data")
        print(f"data vectors: {len(data)}; unordered pairs: {pairs}; distinct |norm|: {len(norms)}")
        print(f"max |norm|: {max(norms)}")
        print(f"L16 = lcm of |norm| = {lcm}")
        print("factorization: " + " * ".join(f"{q}^{e}" if e > 1 else str(q) for q, e in sorted(fac.items())))
        print(f"prime support ({len(support)}): {support}")
        print(f"max exponent: {kmax}")
        print(f"E16 = primes = 1 (mod 16) in the support ({len(exceptional)}): {exceptional}")
        print(f"scan p = 1 (mod 16), p <= {SCAN}: {len(scan)} primes; count != 464 exactly on E16: True")
        print("witnesses (p, g, datum1, datum2, distinct values):")
        for p, g, d1, d2, cnt in witnesses:
            print(f"  {p} {g} {d1[:3]} {d2[:3]} {cnt}")
        print("PASS")
        return

    print("-- BEGIN GENERATED (scripts/probes/s16_l12_order16_lean_certificate.py --lean)")
    codes = [sum((x + 1) * 5 ** i for i, x in enumerate(d[3])) for d in data]
    print(f"def dataCodes : List ℕ := {codes}")
    print("def L16 : ℕ := " + " * ".join(f"{q} ^ {e}" if e > 1 else str(q) for q, e in sorted(fac.items())))
    print(f"def primeSupport : List ℕ := {support}")
    print(f"def supportExponent : ℕ := {kmax}")
    print(f"def exceptional16 : List ℕ := {exceptional}")
    print("-- witnesses")
    for p, g, d1, d2, cnt in witnesses:
        e1 = f"⟨{d1[0]}, ⟨{fmt_finset(d1[1])}, {fmt_finset(d1[2])}⟩⟩"
        e2 = f"⟨{d2[0]}, ⟨{fmt_finset(d2[1])}, {fmt_finset(d2[2])}⟩⟩"
        print(f"W {p} {g} | {e1} | {e2}")
    print("-- END GENERATED")


if __name__ == "__main__":
    main()
