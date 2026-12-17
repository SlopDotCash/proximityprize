#!/usr/bin/env python3
"""Exact controls for multi-run-fibre-safety.md.

Standard-library integer arithmetic only. The modular polynomial routines are
independent implementations; production counts replay the existing attributed
pole-palette histogram. These tests are not production-size enumeration, and
small-field successes are not used to infer characteristic transfer.
"""

from collections import defaultdict
from itertools import combinations
from math import comb, prod
from random import Random
import json

from sponsor_ceilings.pole_palette import histogram

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)


def emit(**data):
    print(json.dumps(data, sort_keys=True), flush=True)


def signature(mask, n, runs, width):
    endpoints = [i for i in range(n) if ((mask >> i) ^ (mask >> ((i - 1) % n))) & 1]
    assert len(endpoints) <= 2 * runs
    endpoints += [0] * (2 * runs - len(endpoints))
    return ((mask >> (n - 1)) & 1, tuple(sorted(i // width for i in endpoints)))


def variable_sites(sig, n, width):
    # A cell's last site is already fixed by its endpoint parity.
    return sum(
        1 << j for cell in set(sig[1]) for j in range(cell * width, min(n, (cell + 1) * width) - 1)
    )


def run_count(mask, n):
    return sum(((mask >> i) & 1) and not ((mask >> ((i - 1) % n)) & 1) for i in range(n))


def max_clique_size(adjacency):
    best = 0

    def search(candidates, size):
        nonlocal best
        best = max(best, size)
        while candidates:
            if size + candidates.bit_count() <= best:
                return
            bit = candidates & -candidates
            candidates ^= bit
            v = bit.bit_length() - 1
            search(candidates & adjacency[v], size + 1)

    search((1 << len(adjacency)) - 1, 0)
    return best


def endpoint_controls():
    checked = comparisons = clique_checks = 0
    for n in range(3, 13):
        for runs in range(1, 4):
            for width in range(1, n + 1):
                groups = defaultdict(list)
                for mask in range(1 << n):
                    if run_count(mask, n) <= runs:
                        groups[signature(mask, n, runs, width)].append(mask)
                cells = (n + width - 1) // width
                assert len(groups) <= 2 * comb(cells + 2 * runs - 1, 2 * runs)
                for sig, masks in groups.items():
                    U = variable_sites(sig, n, width)
                    assert U.bit_count() <= 2 * runs * (width - 1)
                    anchor = masks[0] & ~U
                    for mask in masks:
                        assert mask & ~U == anchor
                        checked += 1
    # Include arbitrary holes, including holes outside uncertain endpoint cells.
    for n in range(4, 9):
        for runs in (1, 2):
            for width in (1, 2, 3):
                for s in (0, 1, 2):
                    groups = defaultdict(set)
                    anchors = {}
                    for envelope in range(1 << n):
                        if run_count(envelope, n) > runs:
                            continue
                        sig = signature(envelope, n, runs, width)
                        U = variable_sites(sig, n, width)
                        anchors[sig] = envelope & ~U
                        sites = [i for i in range(n) if envelope >> i & 1]
                        for h in range(min(s, len(sites)) + 1):
                            for holes in combinations(sites, h):
                                mask = envelope ^ sum(1 << j for j in holes)
                                groups[sig, mask.bit_count()].add(mask)
                    for (sig, t), support_set in groups.items():
                        U = variable_sites(sig, n, width)
                        supports = sorted(support_set)
                        for a in supports:
                            assert ((a & ~U) ^ anchors[sig]).bit_count() <= s
                        for a, b in combinations(supports, 2):
                            assert ((a ^ b) & U).bit_count() >= (a ^ b).bit_count() - 2 * s
                            comparisons += 1
                        for g in range(s + 1, t + 1):
                            delta = 4 * (g - s) - U.bit_count()
                            if delta <= 0:
                                continue
                            cap = 4 * (g - s) // delta
                            if cap >= len(supports):
                                continue
                            adjacency = [0] * len(supports)
                            for i, a in enumerate(supports):
                                for j, b in enumerate(supports):
                                    if (a ^ b).bit_count() >= 2 * g:
                                        adjacency[i] |= 1 << j
                            assert max_clique_size(adjacency) <= cap
                            clique_checks += 1
    # Localized Plotkin equality: 4 words in 3 uncertain binary coordinates.
    inside = (0b000, 0b011, 0b101, 0b110)
    outside = (1, 2, 4, 8)
    assert all((a ^ b).bit_count() == 2 for a, b in combinations(inside, 2))
    assert all(
        (inside[i] ^ inside[j]).bit_count() + (outside[i] ^ outside[j]).bit_count() == 4
        for i, j in combinations(range(4), 2)
    )
    assert 4 * (4 * (2 - 1) - 3) == 4 * (2 - 1)
    # When s=g, arbitrarily many outside one-hot words defeat a finite cap.
    assert all((a ^ b).bit_count() == 2 for a, b in combinations((1 << i for i in range(64)), 2))
    emit(
        test="cyclic_endpoint_and_sparse_hole_controls",
        envelope_checks=checked,
        sparse_pair_checks=comparisons,
        exact_clique_checks=clique_checks,
        plotkin_equality=True,
        zero_gap_failure=True,
    )


def mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def evaluate(a, x, p):
    out = 0
    for y in reversed(a):
        out = (out * x + y) % p
    return out


def locator(xs, p):
    out = [1]
    for x in xs:
        out = mul(out, [-x % p, 1], p)
    return out


def root(p, n):
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("no exact-order root")


def rank(rows, p):
    if not rows:
        return 0
    rows = [row[:] for row in rows]
    pivot = 0
    for col in range(len(rows[0])):
        index = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if index is None:
            continue
        rows[pivot], rows[index] = rows[index], rows[pivot]
        inverse = pow(rows[pivot][col], -1, p)
        rows[pivot] = [x * inverse % p for x in rows[pivot]]
        for i in range(pivot + 1, len(rows)):
            coefficient = rows[i][col]
            rows[i] = [(a - coefficient * b) % p for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
        if pivot == len(rows):
            break
    return pivot


def interpolate(xs, ys, p):
    out = [0] * len(xs)
    for i, x in enumerate(xs):
        basis = locator(xs[:i] + xs[i + 1 :], p)
        scale = ys[i] * pow(evaluate(basis, x, p), -1, p) % p
        for j, value in enumerate(basis):
            out[j] = (out[j] + scale * value) % p
    assert all(evaluate(out, x, p) == y for x, y in zip(xs, ys))
    return out


def lifted_rank_controls():
    rng = Random(2808)
    matrices = products = receiver_checks = puncture_failures = 0
    for p, n in ((17, 16), (97, 32), (193, 64), *((p, 64) for p in PRIMES)):
        z = root(p, n)
        a = 3
        for d in (1, 2, 4, 8):
            q = n // d
            quotient_root = pow(z, d, p)
            quotient_scale = pow(a, d, p)
            for trial in range(32):
                M = (trial if trial < n else rng.randrange(n)) % n
                blocks = [(rng.randrange(q), rng.randrange(q + 1)) for _ in range(1 + trial % 8)]
                columns = []
                for start, length in blocks:
                    upstairs = [
                        a * pow(z, (start + j) % q + h * q, p) % p
                        for j in range(length)
                        for h in range(d)
                    ]
                    P = locator(upstairs, p)
                    Q = locator(
                        [
                            quotient_scale * pow(quotient_root, start + j, p) % p
                            for j in range(length)
                        ],
                        p,
                    )
                    expanded = [0] * (d * length + 1)
                    expanded[::d] = Q
                    assert expanded == P
                    products += 1
                    for shift in range(M - d * length + 1):
                        columns.append([0] * shift + P + [0] * (M - d * length - shift))
                prediction = 0
                for r in range(min(d, M + 1)):
                    mr = (M - r) // d
                    T = {(start - j) % q for start, b in blocks for j in range(mr - b + 1)}
                    prediction += min(mr + 1, len(T))
                matrix = [list(row) for row in zip(*columns)]
                assert rank(matrix, p) == prediction, (p, n, d, M, blocks)
                matrices += 1
            # Actual scalar receiver with independently interpolated fibre rows.
            k = n // (2 * d)
            message = [rng.randrange(p) for _ in range(d * k)]
            residues = [message[r::d] for r in range(d)]
            for j in range(q):
                xs = [a * pow(z, j + h * q, p) % p for h in range(d)]
                y = pow(xs[0], d, p)
                assert all(pow(x, d, p) == y for x in xs)
                ys = (
                    [evaluate(message, x, p) for x in xs]
                    if j % 3 == 0
                    else [rng.randrange(p) for _ in xs]
                )
                receiver_row = interpolate(xs, ys, p)
                full_match = all(evaluate(message, x, p) == v for x, v in zip(xs, ys))
                residue_match = all(
                    evaluate(residues[r], y, p) == receiver_row[r] for r in range(d)
                )
                assert full_match == residue_match
                receiver_checks += 1
                if d > 1:
                    # d-1 matches cannot be substituted for the complete fibre.
                    puncture = locator(xs[:-1], p)
                    assert all(evaluate(puncture, x, p) == 0 for x in xs[:-1])
                    assert evaluate(puncture, xs[-1], p) != 0
                    assert puncture[-1] == 1
                    puncture_failures += 1
    emit(
        test="lifted_locator_rank_and_arbitrary_receiver",
        exact_matrices=matrices,
        independently_multiplied_fibre_locators=products,
        full_fibre_equivalences=receiver_checks,
        punctured_fibre_counterexamples=puncture_failures,
    )


def lifted_message_controls():
    checks = forbidden = boundary = 0
    # Work directly in original message coefficients. No residue splitting
    # is used in constructing this matrix, so the dimension test is independent.
    for p in (97, *PRIMES):
        n = 32 if p == 97 else 64
        z = root(p, n)
        for d in (2, 4):
            quotient_order = n // d
            for m in (3, 4):
                for b in (m - 1, m):
                    if m * b > quotient_order:
                        continue
                    g = 2
                    degree = d * ((m - 1) * b - g + 1) - 1
                    for selected in (m - 1, m):
                        columns = (selected - 1) * (degree + 1)
                        rows = []
                        for block in range(m):
                            hit = [i for i in range(selected) if i != block]
                            for j in range(block * b, (block + 1) * b):
                                for h in range(d):
                                    x = pow(z, j + h * quotient_order, p)
                                    powers = [pow(x, k, p) for k in range(degree + 1)]
                                    for other in hit[1:]:
                                        row = [0] * columns
                                        for index, sign in ((other, 1), (hit[0], -1)):
                                            if index:
                                                offset = (index - 1) * (degree + 1)
                                                row[offset : offset + degree + 1] = [
                                                    sign * v % p for v in powers
                                                ]
                                        rows.append(row)
                        nullity = columns - rank(rows, p)
                        assert nullity == d * max(0, b - (selected - 1) * (g - 1))
                        checks += 1
                        forbidden += nullity == 0
                        boundary += selected == m and b == m and nullity == d
    emit(
        test="interlaced_high_arity_original_message_systems",
        exact_nullities=checks,
        full_family_exclusions=forbidden,
        one_step_boundary_dimensions=boundary,
    )


def binomial_independent(n, k):
    return prod(range(n - k + 1, n + 1)) // prod(range(1, k + 1))


def production_controls():
    n, k, t = 2**30, 2**29, 549453955
    B = PRIMES[-1] // 2**128
    g = t - k + 1
    assert (g, B) == (12583044, 154095187621958656428822154526901524485)
    packages = (
        (10, 1000000, 20, 2200779, 488, 1),
        (8, 100000, 17, 2937187, 366, n // 4),
        (7, 5000000, 15, 2022146, 531, n // 4),
    )
    totals = []
    for r, s, C, w, cells, charts in packages:
        assert 0 <= s < g and C * r * (w - 1) <= 2 * (g - s) * (C - 1)
        assert (n + w - 1) // w <= cells
        signatures = 2 * comb(cells + 2 * r - 1, 2 * r)
        assert signatures == 2 * binomial_independent(cells + 2 * r - 1, 2 * r)
        total = charts * C * signatures
        assert total < B
        totals.append(total)
    chart_sum = one_run_sum = 0
    for j in range(30):
        d = 2**j
        q, kq = n // d, k // d
        tq, sq = (t + d - 1) // d, 100000 // d
        wq = (2937187 + d - 1) // d
        gq = tq - kq + 1
        assert sq < gq and q <= 366 * wq
        assert 17 * 8 * (wq - 1) <= 2 * (gq - sq) * 16
        charts = max(1, q // 4)
        chart_sum += charts
        one_run_sum += charts * max(1, (q - kq - 1) // (tq - kq))
    assert (chart_sum, one_run_sum) == (536870912, 22548572972)
    U = chart_sum * 17 * 2 * comb(381, 16)
    assert U == 124982608495721577657334741512644198400 < B
    # Production interlaced seven-message obstruction and the one-step boundary.
    d, q, kq, tq = 2**20, 1024, 512, 525
    assert d * q == n and d * kq == k and tq == (t + d - 1) // d
    gq, m, b, c = tq - kq + 1, 7, 78, 57
    assert (gq, (m - 1) * (gq - 1)) == (14, b)
    assert c + (m - 1) * b == tq and c + m * b <= q and 0 <= c < kq
    assert all(b - (h - 1) * (gq - 1) > 0 for h in range(2, m))
    assert b - (m - 1) * (gq - 1) == 0
    assert c - (m - 1) + (m - 1) * (b + 1) == tq and c - (m - 1) == 51
    assert b + 1 - (m - 1) * (gq - 1) == 1 and d * tq == 550502400 >= t
    # Replay the earlier pole-palette population; do not merely assume its count.
    counts = histogram(6, 5, 130, 7)
    assert (sum(counts.values()), len(counts)) == (8213445, 11306)
    left, population = 15650, 0
    for weight, count in sorted(counts.items(), reverse=True):
        take = min(left, count)
        population += take * weight
        left -= take
        if not left:
            break
    assert left == 0 and population == 38822103804192483510242894437853911725176
    M = (population + 255) // 256
    assert M == 151648842985126888711886306397866842677
    assert 2 * (131 * 2**21 - 1 + 2**21 // (2 * 15650)) == 549453956 > t
    coarse_caps = []
    for j in range(23, 30):
        d = 2**j
        q, kq, tq = n // d, k // d, (t + d - 1) // d
        numerator, denominator = comb(q, kq), comb(tq, kq)
        assert numerator == binomial_independent(q, kq)
        assert denominator == binomial_independent(tq, kq)
        coarse_caps.append(numerator // denominator)
    coarse_total = sum(coarse_caps)
    assert coarse_total == 11166035450782323070049490449181465
    enlarged = U + coarse_total
    assert enlarged == 124993774531172359980404791003093379865 < B
    assert M - enlarged == 26655068453954528731481515394773462812
    assert 1729 * B < 10000 * (M - enlarged)
    outside = M - U
    assert outside == 26666234489405311054551564885222644277
    assert 173 * B < 1000 * outside and 1000 * M > 984 * B and M < B
    emit(
        test="production_exact_integer_certificates",
        structured_package_caps=totals,
        all_scale_eight_run_cap=U,
        budget=B,
        all_scale_one_run_cap=one_run_sum,
        arbitrary_support_coarse_caps=coarse_caps,
        enlarged_class_cap=enlarged,
        actual_messages_outside_enlarged_class_at_least=M - enlarged,
        earlier_actual_list_size=M,
        actual_messages_outside_eight_run_class_at_least=outside,
        scope="structured upper bounds and actual-list obstruction; no unrestricted cutoff",
    )


if __name__ == "__main__":
    endpoint_controls()
    lifted_rank_controls()
    lifted_message_controls()
    production_controls()
    emit(status="PASS", arithmetic="exact integers and modular fields; no floating point")
