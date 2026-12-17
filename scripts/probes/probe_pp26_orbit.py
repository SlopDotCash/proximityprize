#!/usr/bin/env python3
"""Exact cyclic occupancy, coset-weight, and RS fibre-list regressions.

Standard library only. No floating point, external services, or Lean claims.
Run: python3 -B scripts/probes/probe_pp26_orbit.py
See docs/research/proximity-gap/pp26-orbit.md for statements and proofs.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from fractions import Fraction
from itertools import combinations
from math import comb, gcd, prod


def ceildiv(a, b):
    assert b > 0
    return -(-a // b)


def windows(bits, m):
    n = len(bits)
    assert 1 <= m <= n
    x = sum(bits[:m])
    out = []
    for j in range(n):
        out.append(x)
        x += bits[(j + m) % n] - bits[j]
    return out


def ramp(h, cap):
    """Sum of min(cap, i, h+1-i), i=1,...,h."""
    if h < 2 * cap - 1:
        return (h + 1) ** 2 // 4
    return h * cap - cap * (cap - 1)


def occupancy_bound(n, t, m, a):
    assert 0 <= t <= n and 1 <= m <= n and 1 <= a <= m + 1
    low, high = max(0, m + t - n), min(m, t)
    if a <= low:
        return n
    if a > high:
        return 0
    cap = high - a + 1
    excess = m * t - n * (a - 1)
    if excess <= 0:
        return 0
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi) // 2
        if mid == n or ramp(mid, cap) >= excess:
            hi = mid
        else:
            lo = mid + 1
    d = gcd(n, m)
    orbit = d * ceildiv(excess, d * cap)
    return max(lo, orbit)


def balanced(n, t):
    return [((i + 1) * t) // n - (i * t) // n for i in range(n)]


def balanced_good(n, t, m, a):
    b, r = divmod(m * t, n)
    return n if a <= b else r if a == b + 1 else 0


def test_occupancy():
    checked = 0
    minima = {}
    for n in range(2, 13):
        for mask in range(1 << n):
            bits = [(mask >> j) & 1 for j in range(n)]
            t = sum(bits)
            for m in range(1, n + 1):
                xs = windows(bits, m)
                assert sum(xs) == m * t
                assert all(abs(xs[(j + 1) % n] - xs[j]) <= 1 for j in range(n))
                d = gcd(n, m)
                for start in range(d):
                    orbit = [(start + j * m) % n for j in range(n // d)]
                    assert sum(xs[j] for j in orbit) == (m // d) * t
                hist = [0] * (m + 2)
                for x in xs:
                    hist[x] += 1
                good = n
                for a in range(1, m + 2):
                    good -= hist[a - 1]
                    key = (n, t, m, a)
                    minima[key] = min(minima.get(key, n), good)
                    assert good >= occupancy_bound(*key), (key, xs, good)
                    if 0 < good < n:
                        cap = min(m, t) - a + 1
                        assert m * t <= n * (a - 1) + ramp(good, cap)
                    checked += 1
        for t in range(n + 1):
            bits = balanced(n, t)
            for m in range(1, n + 1):
                xs = windows(bits, m)
                assert max(xs) - min(xs) <= 1
                for a in range(1, m + 2):
                    assert sum(x >= a for x in xs) == balanced_good(n, t, m, a)
    examples = [(12, 7, 6, 4), (12, 8, 5, 4), (12, 8, 7, 5)]
    print("exhaustive cyclic occupancy comparisons:", checked)
    for n, t, m, a in examples:
        cap = min(m, t) - a + 1
        old = max(0, ceildiv(m * t - n * (a - 1), cap))
        print(
            "occupancy (n,t,m,a), mean, new, exact:",
            (n, t, m, a),
            old,
            occupancy_bound(n, t, m, a),
            minima[n, t, m, a],
        )
    return minima


def test_weight_symmetrization(minima):
    cases = 0
    for n in range(3, 9):
        for t in range(n + 1):
            supports = []
            for chosen in combinations(range(n), t):
                bits = [int(j in chosen) for j in range(n)]
                supports.append(bits)
            for m in range(1, n + 1):
                for a in range(1, m + 2):
                    profiles = [[int(x >= a) for x in windows(bits, m)] for bits in supports]
                    for mode in range(3):
                        weights = [Fraction((j * j + 3 * mode * j + mode) % 7, 3) for j in range(n)]
                        value = min(
                            sum(w * x for w, x in zip(weights, profile)) for profile in profiles
                        )
                        uniform = sum(weights) * minima[n, t, m, a] / n
                        assert value <= uniform
                        cases += 1
    # A genuinely mixed-length, unequal-weight example: average every rotation
    # of the balanced support, rather than separate minimizers for each length.
    for n in range(3, 16):
        for t in range(n + 1):
            bits = balanced(n, t)
            charts = [
                (m, (m + 1) // 2, [Fraction((j + 2 * m) % 5, 2) for j in range(n)])
                for m in range(1, n + 1)
            ]
            loads = []
            for shift in range(n):
                rotated = bits[shift:] + bits[:shift]
                loads.append(
                    sum(
                        sum(w * int(x >= a) for w, x in zip(ws, windows(rotated, m)))
                        for m, a, ws in charts
                    )
                )
            target = sum(sum(ws) * balanced_good(n, t, m, a) / n for m, a, ws in charts)
            assert sum(loads) / n == target and min(loads) <= target
            cases += 1
    print("unequal-weight and mixed-length comparisons:", cases)


def test_coset_weights():
    cases = 0
    # Cyclic multiplicative group represented by exponents modulo N=n*d.
    for n in range(2, 6):
        for d in range(1, 6):
            N = n * d
            for length in range(1, 2 * d + 3):
                shifts = list(range(length))  # includes quotient wraparound
                covered = {((j + d * x) % N) for j in shifts for x in range(n)}
                assert len(covered) == n * min(length, d)
                rewards = [Fraction((j * j + 2) % 7, 3) for j in shifts]
                required = {
                    r: max(rewards[j] for j in shifts if j % d == r)
                    for r in {j % d for j in shifts}
                }
                for t in range(1, n + 1):
                    w = {x: required[x % d] / t for x in covered}
                    optimum = Fraction(n, t) * sum(required.values())
                    assert sum(w.values()) == optimum
                    for j in shifts:
                        for A in combinations(range(n), t):
                            assert sum(w[(j + d * x) % N] for x in A) >= rewards[j]
                    # A nonconstant feasible weight, generated independently;
                    # its exact worst t-set sums imply the stated lower bound.
                    z = {x: Fraction((x * x + length) % 11, 5) for x in covered}
                    loads = [sum(sorted(z[(j + d * x) % N] for x in range(n))[:t]) for j in shifts]
                    req = {
                        r: max(loads[j] for j in shifts if j % d == r)
                        for r in {j % d for j in shifts}
                    }
                    assert sum(z.values()) >= Fraction(n, t) * sum(req.values())
                    cases += 1
    print("weighted coset optima, including wraparound:", cases)


FACTORS = {
    2: {},
    3: {2: 1},
    5: {2: 2},
    17: {2: 4},
    257: {2: 8},
    65537: {2: 16},
    2013265921: {2: 27, 3: 1, 5: 1},
    18446744069414584321: {2: 32, 3: 1, 5: 1, 17: 1, 257: 1, 65537: 1},
}
ROOTS = {}


def certify_prime(p):
    """Recursive full-factor Lucas certificate, not probable-prime testing."""
    if p in ROOTS:
        return ROOTS[p]
    if p == 2:
        ROOTS[p] = 1
        return 1
    fac = FACTORS[p]
    assert prod(q**e for q, e in fac.items()) == p - 1
    for q in fac:
        certify_prime(q)
    for g in range(2, 1000):
        if pow(g, p - 1, p) == 1 and all(gcd(pow(g, (p - 1) // q, p) - 1, p) == 1 for q in fac):
            ROOTS[p] = g
            return g
    raise AssertionError(("no certificate", p))


def rank_mod(matrix, p):
    a = [row[:] for row in matrix]
    row = 0
    for col in range(len(a[0])):
        pivot = next((r for r in range(row, len(a)) if a[r][col] % p), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        inv = pow(a[row][col], -1, p)
        a[row] = [(x * inv) % p for x in a[row]]
        for r in range(len(a)):
            if r != row and a[r][col]:
                mult = a[r][col]
                a[r] = [(x - mult * y) % p for x, y in zip(a[r], a[row])]
        row += 1
        if row == len(a):
            break
    return row


def test_shift_rank():
    cases = 0
    p = 97
    # Trial division is a complete primality certificate at this size.
    assert all(p % r for r in range(2, 10))
    gamma = next(g for g in range(2, p) if all(pow(g, 96 // r, p) != 1 for r in (2, 3)))
    for n in (4, 8, 16, 24, 32, 48):
        d = (p - 1) // n
        for h in range(1, min(d, 8) + 1):
            for shifts in (
                list(range(h)),
                [j * d for j in range(h)],
                [j // 2 for j in range(2 * h)],
                list(range(2 * d + 1)),
            ):
                matrix = [[pow(gamma, u * n * j, p) for j in range(h)] for u in shifts]
                assert rank_mod(matrix, p) == min(h, len({u % d for u in shifts}))
                cases += 1
    print("exact monomial shift-rank comparisons:", cases)


def mul(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return c


def evaluate(coeffs, x, p):
    y = 0
    for c in reversed(coeffs):
        y = (y * x + c) % p
    return y


def fibre_envelope(m, s, occupied):
    q, r = divmod(m, s)
    return q * occupied + min(occupied, r)


def chart_margin(n, k, s):
    """Exact maximum of (L+1)*envelope(m)-L*k-m over all valid charts.

    A period-respecting chart has k<m and (L+1)*m<2*n.
    Enumerate residues m mod s; dependence on floor(m/s) is affine.
    """
    occupied = k // (n // s) + 1
    best = None
    checked = 0
    for L in range(1, 2 * n // (k + 1)):
        lower, upper = k + 1, (2 * n - 1) // (L + 1)
        if upper < lower:
            continue
        for r in range(s):
            qlo = max(0, ceildiv(lower - r, s))
            qhi = (upper - r) // s
            if qlo > qhi:
                continue
            for q in {qlo, qhi}:
                m = q * s + r
                margin = (L + 1) * fibre_envelope(m, s, occupied) - L * k - m
                candidate = (margin, L, m)
                best = candidate if best is None else max(best, candidate)
                checked += 1
    return best, checked


def test_chart_optimizer():
    cases = 0
    for n in (16, 32, 64, 128):
        for s in (4, 8, 16):
            if s > n:
                continue
            for den in (2, 4):
                k = n // den
                a = s // den + 1
                brute = max(
                    ((L + 1) * fibre_envelope(m, s, a) - L * k - m, L, m)
                    for m in range(k + 1, n + 1)
                    for L in range(1, 2 * n // (k + 1))
                    if (L + 1) * m < 2 * n
                )
                assert chart_margin(n, k, s)[0] == brute
                cases += 1
    print("residue optimizer versus exhaustive charts:", cases)


def test_fibre_lists():
    n, s, h, k, d = 64, 16, 4, 32, 8
    chosen_sets = list(combinations(range(1, s), d))
    expected_supports = []
    max_excess = None
    for chosen in chosen_sets:
        selected = set(chosen)
        bits = [int(i % s in selected or (i % s == 0 and i != n - s)) for i in range(n)]
        assert sum(bits) == k + h - 1
        expected_supports.append(bits)
        for m in range(1, n + 1):
            assert max(windows(bits, m)) <= fibre_envelope(m, s, d + 1)
        for L in (1, 2):
            for m in range(k + 1, (2 * n - 1) // (L + 1) + 1):
                excess = (L + 1) * max(windows(bits, m)) - L * k - m
                max_excess = excess if max_excess is None else max(max_excess, excess)
    assert max_excess <= 0
    print("all 6435 fibre supports: largest chart excess =", max_excess)
    for p in (257, 65537, 2013265921, 18446744069414584321):
        root = certify_prime(p)
        theta = pow(root, (p - 1) // n, p)
        assert pow(theta, n, p) == 1 and pow(theta, n // 2, p) != 1
        grid = [pow(theta, i, p) for i in range(n)]
        quotient = [pow(theta, h * j, p) for j in range(s)]
        anchor = [grid[s * j] for j in range(h - 1)]
        U = [1]
        for x in anchor:
            U = mul(U, [-x % p, 1], p)
        centre = [0] * k + U
        seen = set()
        for chosen, expected in zip(chosen_sets, expected_supports):
            small = [1]
            for j in chosen:
                small = mul(small, [-quotient[j] % p, 1], p)
            lifted = [0] * (d * h + 1)
            for j, c in enumerate(small):
                lifted[j * h] = c
            locator = mul(U, lifted, p)
            f = [(x - y) % p for x, y in zip(centre, locator)]
            assert all(c == 0 for c in f[k:])
            coeffs = tuple(f[:k])
            assert coeffs not in seen
            seen.add(coeffs)
            actual = [int(evaluate(coeffs, x, p) == evaluate(centre, x, p)) for x in grid]
            assert actual == expected
        assert len(seen) == comb(s - 1, d) == 6435
        print("prime, certified primitive element, distinct 35-hit messages:", p, root, len(seen))


def test_production():
    n, s = 1 << 30, 512
    h = n // s
    for den in (2, 4, 8, 16):
        k, d = n // den, s // den
        population = comb(s - 1, d)
        assert population > 1 << 128
        t = k + h - 1
        best, checks = chart_margin(n, k, s)
        assert best[0] < 0
        # Fractional thresholds: exact minimization over all L, not floats.
        R = Fraction(1, den)
        candidates = [(Fraction(1, L + 1) + L * R / 2, L) for L in range(1, 2 * den)]
        value, L = min(candidates)
        assert value * value > R
        rho = R + Fraction(1, s)
        C = s * rho * (1 - rho)
        assert value - rho > Fraction(1, 8) and C <= 128
        assert 16384 > s + den and -16384 // 4 + 4096 == 0
        assert chart_margin(16384, 16384 // den, s)[0][0] < 0
        print(
            "production rate, hits, errors, list floor(log2), max chart excess/L/m, endpoint checks:",
            f"1/{den}",
            t,
            n - t,
            population.bit_length() - 1,
            best,
            checks,
        )
        print("best limiting progression agreement and L:", value, L)


def main():
    minima = test_occupancy()
    test_weight_symmetrization(minima)
    test_coset_weights()
    test_shift_rank()
    test_chart_optimizer()
    test_fibre_lists()
    test_production()
    print("PASS: all comparisons exact; mathematical proofs are in the accompanying note.")


if __name__ == "__main__":
    main()
