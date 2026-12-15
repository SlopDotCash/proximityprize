#!/usr/bin/env python3
"""Small-prime numerical sanity check for HeathBrownKonyaginStepanov.lean.

For the 11 primes listed in `main` and every subgroup order t | p - 1 with t^3 <= p^2 it checks:
1. the coset-incidence bound N^3 <= 64 * k^2 * t^2 on the k most populated cosets, for every k;
2. the energy identity E_+(H) = t^2 + t * sum_cosets c^2 and the bound E_+(H)^2 <= 2809 * |H|^5;
3. (only for p <= 769, in floating point) the exponential-sum bound
   |sum_{h in H} e_p(a*h)|^8 <= 2809 * p^2 * |H|^3 on coset representatives a.
It also re-checks the integer side conditions of the t = 2^30 certificate (A = D = 1154109,
B = 930, C = 1862) and that they give the bound 2,595,717.  That last check is arithmetic on the
parameters only; nothing is counted inside a production-size field.

Not exercised here: the sparse root-multiplicity lemma and the linear-independence lemma.  The
Lean file is the proof; this script is only a regression check on small cases.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import cmath
import math


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"no primitive root for {p}")


def additive_energy(p: int, H: list) -> int:
    counts = {}
    for x in H:
        for y in H:
            s = (x + y) % p
            counts[s] = counts.get(s, 0) + 1
    return sum(v * v for v in counts.values())


def main() -> None:
    inc_checks = 0
    energy_checks = 0
    charsum_checks = 0

    # Sweep primes p and subgroups H with |H|^3 <= p^2
    primes = [101, 199, 307, 401, 509, 641, 769, 1009, 1201, 1601, 2017]
    for p in primes:
        g = primitive_root(p)
        phi = p - 1
        divs = [t for t in range(1, phi + 1) if phi % t == 0 and t ** 3 <= p ** 2]
        for t in divs:
            step = phi // t
            H = [pow(g, step * j, p) for j in range(t)]
            H_set = set(H)
            # Group H - 1 into cosets of H by x^t mod p
            coset_counts = {}
            for h in H:
                z = (h - 1) % p
                if z == 0:
                    continue
                gam = pow(z, t, p)
                coset_counts[gam] = coset_counts.get(gam, 0) + 1
            counts_sorted = sorted(coset_counts.values(), reverse=True)
            assert sum(counts_sorted) == t - 1

            # Check incidence bound N^3 <= 64 * k^2 * t^2 for all k = 1..len
            pref = 0
            for idx, cnt in enumerate(counts_sorted, start=1):
                pref += cnt
                assert pref ** 3 <= 64 * (idx ** 2) * (t ** 2), (
                    f"Incidence fail p={p} t={t} k={idx}: N={pref}"
                )
                inc_checks += 1

            # Check exact energy identity and E_+(H)^2 <= 2809 * t^5
            E = additive_energy(p, H)
            E_formula = t * t + t * sum(c * c for c in counts_sorted)
            assert E == E_formula, f"Energy identity mismatch p={p} t={t}: {E} != {E_formula}"
            assert E * E <= 2809 * (t ** 5), f"Energy bound fail p={p} t={t}: E={E}"
            energy_checks += 1

            # Check HBK exponential sum bound on coset reps
            if p <= 769:
                max_abs = 0.0
                for rep_idx in range(step):
                    a = pow(g, rep_idx, p)
                    s = sum(cmath.exp(2j * math.pi * ((a * h) % p) / p) for h in H)
                    max_abs = max(max_abs, abs(s))
                assert max_abs ** 8 <= 2809 * (p ** 2) * (t ** 3) + 1e-6, (
                    f"CharSum fail p={p} t={t}: max_abs={max_abs}"
                )
                charsum_checks += 1

    # Check exact production certificate at t = 2^30, p >= 2^45
    t = 2 ** 30
    A = D = 1154109
    B = 930
    C = 1862
    assert A * B <= t
    assert (A - 1) + (B - 1) * t < 2 ** 45
    assert 1 * D * (2 * A + D - 1) < 2 * A * B * C
    ub = ((A - 1) + (B + C - 2) * t) // D
    assert ub == 2595717, f"Expected 2595717, got {ub}"

    print(
        f"PASS: inc_checks={inc_checks}, energy_checks={energy_checks}, "
        f"charsum_checks={charsum_checks}, prod_t2_30_single_coset_ub={ub}"
    )


if __name__ == "__main__":
    main()
