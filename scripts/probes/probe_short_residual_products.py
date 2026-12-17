#!/usr/bin/env python3
"""Reproduce short residual products for RS and elliptic lists and MCA.

The source parameters are Table 2 of https://opencryptology.org/2026/3310.
See docs/research/proximity-gap/short-residual-products.md for the proof.
All comparisons, including the self-consistent stage bounds, are integral.
"""

import argparse
from dataclasses import dataclass
from math import comb, isqrt

from replay_pinned_list_floors import N, P_BLS, ROWS

# rate denominator, agreement, derivative cap, jet cap, surplus, Z height, count bits
TABLE = (
    (2, 182427, 10, 56, 6178304, 17119, 102),
    (4, 124466, 16, 76, 4251700, 46840, 103),
    (8, 85224, 20, 105, 22793225, 14116, 101),
    (16, 58354, 24, 143, 18481845, 27118, 101),
)


def interpolation(n, k, hits, b, beta, m=40):
    """Use the conservative coefficient widths valid in both examples."""
    width = [m * hits - 1 - k * t - j for t in range(beta + 1)
             for j in range(min(b, t) + 1)]
    assert 0 not in width  # No degree-zero Riemann-Roch slot in these profiles.
    rank = sum(min(m - i, max(0, min(t, i) - max(0, t - b) + 1))
               for t in range(beta + 1) if k * t < m * hits for i in range(m))
    gap = sum(max(w, 0) for w in width) - n * rank
    assert gap > 0
    height = beta * n * rank // gap
    assert height * gap <= beta * n * rank < (height + 1) * gap
    return gap, height


def dimension(h, z, u):
    return 0 if min(z, u) < 0 else (z + 1) * comb(u + h, h)


@dataclass(frozen=True)
class Stage:
    h: int  # Number of jet variables
    k: int
    height: int
    beta: int

    def cells(self, d, extra):
        z = d * (1 + 2 * self.k * self.height) + extra
        u = d * (1 + 2 * self.k * (self.beta - 1))
        return dimension(self.h, z, u) - dimension(
            self.h, z - self.height, u - self.beta
        )

    def list_bound(self, errors, separation):
        """Separate a hypothetical C+1 messages in dimension C, with no Z."""
        assert 1 <= separation <= errors
        numerator = denominator = 1
        for d in range(1, errors + 1):
            numerator *= errors - separation
            denominator *= errors
            u = d * (1 + 2 * self.k * (self.beta - 1))
            cap = dimension(self.h, 0, u) - dimension(self.h, 0, u - self.beta)
            if numerator * cap < denominator:
                return cap, d
        raise ValueError("No separating product length in search range")

    def bound(self, errors, separation):
        """Minimize the proved upper bound over positive product lengths."""
        assert 1 <= separation <= errors
        numerator = denominator = 1
        best = None
        for d in range(1, errors + 1):
            numerator *= errors - separation
            denominator *= errors
            base = self.cells(d, errors)
            # The base dimension increases in d, and the correction is nonnegative.
            if best is not None and base >= best[0]:
                return best
            slope = self.cells(d, errors + 1) - base
            assert slope >= 0 and self.cells(d, errors + 9) == base + 9 * slope
            loss = slope * numerator
            if loss >= denominator:
                continue
            cap = (base * denominator - loss) // (denominator - loss)
            # A stage of size cap+1 must already exceed its dimension.
            assert self.cells(d, errors + cap * numerator // denominator) <= cap
            assert (cap + 1 - base) * denominator > loss * cap
            if best is None or cap < best[0]:
                best = (cap, d)
        if best is None:
            raise ValueError("No contractive product length in search range")
        return best


def manzur_cut(hits, cap):
    """Theorem 8.1 (23) of ePrint 2026/2617, at the BLS prime."""
    # G lies between G0 and G0 + 1/(cap+1). Scale by N^2.
    errors = N - isqrt(hits * N) - 1
    lower = (N - errors) ** 2 - hits * N
    next_lower = (N - errors - 1) ** 2 - hits * N
    assert 0 <= errors < N - hits and P_BLS >= 2 * cap
    assert 5 * cap * (errors + 1) * N**2 <= lower * (P_BLS // 2**128)
    assert next_lower * (cap + 1) + N**2 < 0
    return errors


def compare(row, elliptic):
    rate, a, b, beta, gap, height, bits = row
    n = 2**18 if elliptic else N
    k = n // rate
    hits = a * (n // 2**18)
    errors = n - hits
    assert hits**2 < n * (k - 1) and hits > k
    surplus, z = interpolation(n, k, hits, b, beta)
    # RS zeros <= k-1. Elliptic zeros <= k.
    separation = (hits - k - int(elliptic)) // 2 + 1
    stages = [Stage(h, k, z, beta) for h in (1, 2)]
    counts = [(b + 1) * (beta + 1), b + 1]
    original = sum(c * s.cells(n, 0) for c, s in zip(counts, stages))
    compressed = [s.bound(errors, separation) for s in stages]
    total = sum(c * value for c, (value, _) in zip(counts, compressed))
    assert total < original
    if elliptic:
        assert (surplus, z, original.bit_length()) == (gap, height, bits)
    else:
        assert total <= P_BLS // 2**128 < original
    print(f"1/{rate} | {hits:,} | {errors:,} | {z:,} | {compressed[0][1]} | "
          f"{compressed[1][1]} | {original.bit_length()} | {total.bit_length()} | {total}")
    lists = [s.list_bound(errors, hits - k + 1 - int(elliptic)) for s in stages]
    list_cap = sum(c * value for c, (value, _) in zip(counts, lists))
    full = (b + 1) * beta * (n * (1 + 2 * k * (beta - 1)) + beta + 2)
    assert list_cap < full
    print(f"    list d={lists[0][1]},{lists[1][1]} | full {full.bit_length()} bits"
          f" | short {list_cap.bit_length()} bits | {list_cap}")
    if not elliptic:
        indirect = manzur_cut(hits, list_cap)
        assert indirect < errors
        print(f"    Manzur with this list cap through {indirect:,} errors")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # The first term alone in (22) exceeds the BLS budget at one error
    # with the larger list caps supplied by the pinned Taylor certificates.
    assert all(2 * row["budget"] > P_BLS // 2**128 for row in ROWS)
    for is_elliptic in (True, False):
        print("Elliptic, n=2^18" if is_elliptic else "Reed-Solomon, n=2^30")
        print("rate | hits | errors | height | d0 | d1 | full bits | short bits | short cap")
        for profile in TABLE:
            compare(profile, is_elliptic)
