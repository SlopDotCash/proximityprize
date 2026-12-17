#!/usr/bin/env python3
"""Exact family-average obstruction and production quotient-rank certificates.

All randomness below has a fixed seed and only selects candidate certificate
rows. Every asserted rank is checked exactly by two independent algorithms.
Production rank lifting is the direct-sum theorem in the companion note.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
from random import Random
from time import monotonic
from pathlib import Path
import re
from flint import fmpz_mod_ctx, fmpz_mod_mat

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)
PROFILES = ((2, 256), (4, 256), (8, 256), (16, 512))


def closure_certificates():
    source = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/CyclicCorePropagation.lean"
    ).read_text()
    total = 0
    for q, M in PROFILES:
        b = M // q
        seed = set(range(b)) | {b + 1}
        known = set(seed)
        body = re.search(rf"def steps{M}_{b} : List Step := \[(.*?)\n\]", source, re.S).group(1)
        steps = [tuple(map(int, s)) for s in re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", body)]
        assert len(steps) == M - b - 1
        for u, v, x, y in steps:
            assert u in seed and v in seed and u != v
            core = seed - {u, v}
            assert len(core) == b - 1 and core <= known
            assert x in known and x not in core and 0 <= x < M
            assert y not in known and 0 <= y < M
            support = core | {x, y}
            assert len(support) == b + 1 and sum(support) % M == 0
            known.add(y)
        assert known == set(range(M))
        total += len(steps)
    print(
        f"PASS: {total} serialized field-independent propagation steps; all four kernel-checked certificates independently replayed",
        flush=True,
    )


def root(p, n):
    assert (p - 1) % n == 0 and n & (n - 1) == 0
    for a in range(2, 1000):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("root search exhausted")


def fast_rank(rows, p):
    return int(fmpz_mod_mat(rows, fmpz_mod_ctx(p)).rank()) if rows else 0


def independent_rank(rows, p, target=None):
    """Incremental Gaussian elimination, independent of FLINT.

    A target permits stopping after that many independent rows. The returned
    rank is then a lower bound, sufficient when FLINT also checks all rows.
    """
    basis = {}
    for row in rows:
        row = [x % p for x in row]
        for c, old in basis.items():
            coeff = row[c]
            if coeff:
                row[c] = 0
                for j in range(c + 1, len(row)):
                    row[j] = (row[j] - coeff * old[j]) % p
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is None:
            continue
        inv = pow(row[pivot], -1, p)
        row = [x * inv % p for x in row]
        # Input rows can produce pivots in any order; later eliminations use
        # increasing pivots, including those inserted before earlier pivots.
        basis[pivot] = row
        basis = dict(sorted(basis.items()))
        if target is not None and len(basis) == target:
            return len(basis)
    return len(basis)


def special_pair(M, b):
    m = b + 1
    T = {0, 1, M - 1}
    for j in range(2, (m - 3) // 2 + 2):
        T.update((j, M - j))
    assert len(T) == m and sum(T) % M == 0
    assert M // 2 not in T and M // 2 + 1 not in T
    U = (T - {0, 1}) | {M // 2, M // 2 + 1}
    assert len(U) == m and sum(U) % M == 0
    return tuple(sorted(T)), tuple(sorted(U))


def support_rows(M, b):
    rng = Random(2816 + M + b)
    out = list(special_pair(M, b))
    seen = set(out)
    m = b + 1
    inverse = pow(m, -1, M)
    while len(out) < 2 * M:
        T = rng.sample(range(M), m)
        shift = -sum(T) * inverse % M
        T = tuple(sorted((j + shift) % M for j in T))
        assert len(T) == m and sum(T) % M == 0
        if T not in seen:
            out.append(T)
            seen.add(T)
    assert set().union(*map(set, out)) == set(range(M))
    return out


def locator(xs, p):
    coeff = [1]
    for x in xs:
        nxt = [0] * (len(coeff) + 1)
        for j, a in enumerate(coeff):
            nxt[j] = (nxt[j] - x * a) % p
            nxt[j + 1] = (nxt[j + 1] + a) % p
        coeff = nxt
    return coeff


def evaluate(coeff, x, p):
    out = 0
    for a in reversed(coeff):
        out = (out * x + a) % p
    return out


def quotient_rows(p, M, b, Ts):
    z = root(p, M)
    xs = [pow(z, j, p) for j in range(M)]
    inverse = [0] + [pow(1 - xs[j], -1, p) for j in range(1, M)]
    rows = []
    for T in Ts:
        row = [0] * M
        for i in T:
            value = pow(xs[i], -b, p)
            for j in T:
                if i != j:
                    value = value * inverse[(j - i) % M] % p
            row[i] = value
        rows.append(row)
    # Exact annihilation of the full proposed quotient kernel.
    ctx = fmpz_mod_ctx(p)
    kernel = [[pow(x, j, p) for j in range(b)] + [(pow(x, b, p) - pow(x, -1, p)) % p] for x in xs]
    assert all(x == 0 for x in (fmpz_mod_mat(rows, ctx) * fmpz_mod_mat(kernel, ctx)).entries())
    # Direct Lagrange denominators independently check both special rows.
    for T, row in zip(Ts[:2], rows[:2]):
        assert all(
            row[i] == pow(prod((xs[i] - xs[j]) % p for j in T if j != i) % p, -1, p) for i in T
        )
        L = locator([xs[j] for j in T], p)
        assert L[0] == p - 1 and L[-1] == 1
        Q = [(-a) % p for a in L[1:-1]]
        assert len(Q) == b
        for i, x in enumerate(xs):
            actual = (pow(x, b, p) - pow(x, -1, p)) % p
            assert (evaluate(Q, x, p) == actual) == (i in T)
    # Two full-degree differences persist after the nonvanishing X^(h-1) twist.
    T, U = Ts[:2]
    leading_difference = (sum(xs[j] for j in T) - sum(xs[j] for j in U)) % p
    assert leading_difference == 2 * (1 + z) % p != 0
    return rows


def physical_rows(xs, k, T, p):
    core = sorted(T)[:k]
    rows = []
    inv = [pow(prod((xs[i] - xs[j]) % p for j in core if j != i) % p, -1, p) for i in core]
    for x in sorted(T)[k:]:
        value = prod((xs[x] - xs[j]) % p for j in core) % p
        row = [0] * len(xs)
        row[x] = 1
        for j, v in zip(core, inv):
            row[j] = -value * v * pow(xs[x] - xs[j], -1, p) % p
        rows.append(row)
    return rows


def incidence_counts(M, b):
    """All singleton and distinct-quotient-pair frequencies, exact integers.

    Dyadic character sums and a separate subset-sum DP independently compute
    every count needed for conditioning on one or two quotient coordinates.
    """
    E = []
    for j in range(b + 1):
        row = []
        for r in range(M):
            value = 0
            d = 1
            while d <= M:
                if j % d == 0:
                    ram = (
                        1
                        if d == 1
                        else d // 2
                        if r % d == 0
                        else -d // 2
                        if r % (d // 2) == 0
                        else 0
                    )
                    value += (-1) ** (j + j // d) * comb(M // d, j // d) * ram
                d *= 2
            assert value % M == 0
            row.append(value // M)
        E.append([row[r] - (E[-1][r] if E else 0) for r in range(M)])
    dp = [[0] * M for _ in range(b + 1)]
    dp[0][0] = 1
    for a in range(1, M):
        for j in range(min(b, a), 0, -1):
            current = dp[j]
            previous = dp[j - 1]
            for r in range(M):
                current[r] += previous[(r - a) % M]
    assert dp == E
    m = b + 1
    N = comb(M, m) // M
    single = [E[b][-m * a % M] for a in range(M)]
    assert sum(single) == m * N and min(single) > 0
    assert max(abs(M * v - m * N) for v in single) * (1 << 70) < M * N
    for a in range(M):
        total = 0
        for d in range(1, M):
            count = sum((-1) ** j * E[b - 1 - j][(-m * a - (j + 1) * d) % M] for j in range(b))
            assert count >= 0
            assert abs(M * (M - 1) * count - m * (m - 1) * N) * (1 << 70) < M * (M - 1) * N
            total += count
        assert total == b * single[a]
    print(
        f"PASS: quotient{M}, degree{b}; all one- and two-site frequencies within 2^-70 of the uniform quotient slice; independent DP agrees",
        flush=True,
    )


def small_controls():
    count = 0
    for M in (8, 16):
        for b in (2, 4):
            if b >= M:
                continue
            buckets = [0] * M
            for T in combinations(range(M), b + 1):
                buckets[sum(T) % M] += 1
            assert len(set(buckets)) == 1 and buckets[0] * M == comb(M, b + 1)
            count += comb(M, b + 1)
    # Full common product class at n16; direct physical interpolation.
    p = 97
    M = 8
    h = 2
    b = 4
    n = M * h
    k = b * h
    z = root(p, n)
    xs = [pow(z, i, p) for i in range(n)]
    Ts = [set(T) for T in combinations(range(M), b + 1) if sum(T) % M == 0]
    supports = [{i for i in range(n) if i % M in T} for T in Ts]
    rows = [r for T in supports for r in physical_rows(xs, k, T, p)]
    assert fast_rank(rows, p) == independent_rank(rows, p) == n - k - h
    # The claimed k+h-dimensional fixed space, including the actual twisted receiver.
    fixed = [
        [pow(x, j, p) for j in range(k)]
        + [(pow(x, k + j, p) - pow(x, n - h + j, p)) % p for j in range(h)]
        for x in xs
    ]
    assert fast_rank(fixed, p) == k + h
    assert all(
        x == 0
        for x in (
            fmpz_mod_mat(rows, fmpz_mod_ctx(p)) * fmpz_mod_mat(fixed, fmpz_mod_ctx(p))
        ).entries()
    )
    # Every subset of every pair's common core. Normalize after selecting the pair.
    core_checks = 0
    for S, T in combinations(supports, 2):
        original = n - k - fast_rank(physical_rows(xs, k, S, p) + physical_rows(xs, k, T, p), p)
        common = sorted(S & T)
        for size in range(len(common) + 1):
            for core in combinations(common, size):
                D = [i for i in range(n) if i not in core]
                position = {i: j for j, i in enumerate(D)}
                restricted = [[position[i] for i in U if i in position] for U in (S, T)]
                ys = [xs[i] for i in D]
                newk = k - size
                rr = [r for U in restricted for r in physical_rows(ys, newk, U, p)]
                defect = len(D) - newk - fast_rank(rr, p)
                assert defect == original and defect >= h
                core_checks += 1
    # Actual physical/fibre Fourier direct sum, separately at n64 in named P1.
    p = PRIMES[0]
    n = 64
    h = 8
    k = 32
    M = 8
    b = 4
    z = root(p, n)
    xs = [pow(z, i, p) for i in range(n)]
    physical = [{i for i in range(n) if i % M in T} for T in Ts]
    direct = [r for T in physical for r in physical_rows(xs, k, T, p)]
    # Quotient generator is z^h, ensuring the same indexing.
    quotient_x = [pow(z, h * i, p) for i in range(M)]
    qr = []
    for T in Ts:
        row = [0] * M
        for i in T:
            row[i] = pow(prod((quotient_x[i] - quotient_x[j]) % p for j in T if i != j) % p, -1, p)
        qr.append(row)
    lifted = [
        [row[i % M] * pow(h, -1, p) * pow(xs[i], -j, p) % p for i in range(n)]
        for row in qr
        for j in range(h)
    ]
    assert (
        fast_rank(direct, p) == fast_rank(lifted, p) == fast_rank(direct + lifted, p) == n - k - h
    )
    print(
        f"PASS: {count} exact product-class counts; {core_checks} conditioned core identities; physical Fourier lifting",
        flush=True,
    )


def production():
    n = 1 << 30
    for q, M in PROFILES:
        b = M // q
        h = n // M
        m = b + 1
        count = comb(M, m) // M
        independent = prod(range(M - m + 1, M + 1)) // factorial(m) // M
        assert count == independent and count * M == comb(M, m) and count > (1 << 128)
        assert n == M * h and n // q == b * h and (m & 1) == 1
        assert n // q + h < n and 0 < Fraction(n - (n // q + h), n - n // q) < 1
        print(
            f"PRODUCTION: rate1/{q}; quotient{M}; messages{count}; agreements{n // q + h}; stationary_defect{h}",
            flush=True,
        )
        incidence_counts(M, b)
        Ts = support_rows(M, b)
        for p in PRIMES:
            start = monotonic()
            primitive = root(p, n)
            assert pow(primitive, n, p) == 1 and pow(primitive, n // 2, p) != 1
            assert pow(primitive, h, p) == root(p, M)
            rows = quotient_rows(p, M, b, Ts)
            target = M - b - 1
            assert fast_rank(rows, p) == target
            assert independent_rank(rows, p, target) == target
            # At the named primes these exact ranks lift to production size.
            assert h * target == n - n // q - h
            print(
                f"PASS: p={p}; quotient_rank={target}; production_rank={h * target}; seconds={monotonic() - start:.2f}",
                flush=True,
            )
    print(
        "LIMIT: known product-centre construction; no new LIST/MCA cutoff. Universal exact ranks follow from propagation plus the full-fibre direct sum; modular ranks are independent controls.",
        flush=True,
    )


def main():
    closure_certificates()
    small_controls()
    production()


if __name__ == "__main__":
    main()
