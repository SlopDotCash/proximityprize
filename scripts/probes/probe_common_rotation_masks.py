#!/usr/bin/env python3
"""Exact common-rotation masks, polynomial aliases, and state-count obstruction.

All tests use integer arithmetic. Large-domain aliases and the 2^407 support
family have written uniform proofs; no production domain is enumerated.
"""

from collections import defaultdict, Counter
from itertools import combinations
import json
import random

P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
TARGETS = (("P1", P1, 578816246, 14), ("P2", P2, 578814772, 14), ("BLS", BLS, 549453955, 44))


def emit(**kw):
    print(json.dumps(kw, sort_keys=True), flush=True)


def rotate_right(x, j, n):
    j %= n
    return ((x >> j) | (x << (n - j))) & ((1 << n) - 1)


def signature(hits, n, shifts):
    errors = ((1 << n) - 1) ^ hits
    return tuple(errors & rotate_right(errors, j, n) for j in shifts)


def support_checks():
    comparisons = 0
    for n in range(3, 13):
        for b in range(3, min(n + 2, 7) + 1):
            groups = defaultdict(list)
            for h in range(1 << n):
                groups[signature(h, n, range(1, b))].append(h)
            for group in groups.values():
                for h, k in combinations(group, 2):
                    r = (h & k).bit_count()
                    a, c = (h & ~k).bit_count(), (k & ~h).bit_count()
                    t = min(h.bit_count(), k.bit_count())
                    assert b * a <= r + a + c and b * c <= r + a + c
                    assert (b - 2) * t <= (b - 1) * r
                    comparisons += 1
    emit(test="all_support_masks", lengths="3..12", collision_pairs=comparisons)


def root(p, n):
    assert (p - 1) % n == 0 and n & (n - 1) == 0
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError


def ev(poly, x, p):
    y = 0
    for c in reversed(poly):
        y = (y * x + c) % p
    return y


def locator(roots, p):
    out = [1]
    for r in roots:
        new = [0] * (len(out) + 1)
        for i, c in enumerate(out):
            new[i] = (new[i] - r * c) % p
            new[i + 1] = (new[i + 1] + c) % p
        out = new
    return out


def interval_partition(n, D, q, b):
    """A/B at b*j,b*j+1. Neighbor buffers are roots, then pad roots."""
    assert q >= 1 and b >= 3 and (b - 2) * q + b <= D and D + 2 * q < n
    A = {b * j for j in range(q)}
    B = {b * j + 1 for j in range(q)}
    assert len(A) == len(B) == q and not A & B
    R = {j % n for x in A | B for j in range(x - b + 1, x + b)} - A - B
    assert len(R) == (b - 2) * q + b
    for j in range(n):
        if len(R) == D:
            break
        if j not in A and j not in B:
            R.add(j)
    W = set(range(n)) - A - B - R
    assert len(R) == D and len(W) == n - D - 2 * q
    color = [0 if j in R else 1 if j in A else 2 if j in B else 3 for j in range(n)]
    allowed = {(0, j) for j in range(4)} | {(j, 0) for j in range(4)} | {(1, 2), (2, 1), (3, 3)}
    assert all((color[x], color[(x + j) % n]) in allowed for x in range(n) for j in range(1, b))
    return A, B, R, W


def check_polynomial_partition(p, n, A, B, R, W, shifts):
    z = root(p, n)
    xs = [pow(z, j, p) for j in range(n)]
    poly = locator([xs[j] for j in sorted(R)], p)
    assert len(poly) - 1 == len(R) and poly[-1] == 1
    vals = [ev(poly, x, p) for x in xs]
    # Independent factored evaluation, including all nonroots.
    for j, x in enumerate(xs):
        direct = 1
        for r in R:
            direct = direct * (x - xs[r]) % p
        assert direct == vals[j] and (direct == 0) == (j in R)
    inv2 = pow(2, -1, p)
    u = [vals[j] if j in A else vals[j] * inv2 % p if j in W else 0 for j in range(n)]
    res0 = u
    res1 = [(a - b) % p for a, b in zip(u, vals)]
    assert sum(x == 0 for x in res0) == len(R) + len(B)
    assert sum(x == 0 for x in res1) == len(R) + len(A)
    assert all(
        res0[x] * res0[(x + j) % n] % p == res1[x] * res1[(x + j) % n] % p
        for x in range(n)
        for j in shifts
    )
    return n * len(tuple(shifts))


def polynomial_controls():
    checks = 0
    for p in (P1, P2, BLS):
        for n, D, q, b in ((64, 31, 4, 6), (128, 63, 4, 14), (512, 255, 5, 44)):
            A, B, R, W = interval_partition(n, D, q, b)
            checks += check_polynomial_partition(p, n, A, B, R, W, range(1, b))
    boundary_checks = 0
    for p in (P1, P2, BLS):
        for n, b in ((8, 4), (16, 4), (16, 8)):
            A = set(range(0, n, b))
            B = {x + 1 for x in A}
            R = set(range(n)) - A - B
            q, D, t = len(A), len(R), n - len(A)
            assert (b - 2) * t == (b - 1) * D
            assert q > 0
            check_polynomial_partition(p, n, A, B, R, set(), range(1, b))
            boundary_checks += 1
    emit(
        test="actual_prime_polynomial_aliases",
        instances=9,
        full_edge_checks=checks,
        strict_inequality_boundary_instances=boundary_checks,
        all_locator_evaluations_independently_checked=True,
    )


def graph_collision(n, D, t, shifts):
    groups = defaultdict(list)
    for h in range(1 << n):
        if h.bit_count() >= t:
            groups[signature(h, n, shifts)].append(h)
    for group in groups.values():
        for h, k in combinations(group, 2):
            if (h & k).bit_count() <= D:
                A = {j for j in range(n) if (k >> j) & 1 and not (h >> j) & 1}
                B = {j for j in range(n) if (h >> j) & 1 and not (k >> j) & 1}
                R = {j for j in range(n) if (h & k) >> j & 1}
                W = set(range(n)) - A - B - R
                return A, B, R, W
    return None


def graph_design_controls():
    results = []
    positive = 0
    for n, D, t in ((8, 3, 5), (16, 7, 9), (16, 3, 6)):
        for size in range(1, 4):
            counts = Counter()
            for shifts in combinations(range(1, n // 2 + 1), size):
                found = graph_collision(n, D, t, shifts)
                if found is None:
                    counts["injective"] += 1
                else:
                    counts["collision"] += 1
                    if positive < 12:
                        check_polynomial_partition(P1, n, *found, shifts)
                        positive += 1
            results.append(dict(n=n, D=D, t=t, rotation_count=size, **counts))
    emit(
        test="exhaustive_small_rotation_designs",
        results=results,
        reconstructed_actual_prime_collisions=positive,
    )


def partition_boundary_controls():
    intervals = 0
    for n in range(8, 81):
        for b in range(3, min(n, 15)):
            for q in range(1, n // b):
                D = (b - 2) * q + b
                if D + 2 * q < n:
                    interval_partition(n, D, q, b)
                    intervals += 1
    # Exhaust every undirected rotation design of up to three steps at n=32.
    # The greedy theorem applies with q=1,D=15, and also permits root padding.
    designs, polynomial_checks = 0, 0
    n, D, q = 32, 15, 1
    for count in range(1, 4):
        for shifts in combinations(range(1, n // 2 + 1), count):
            assert 4 * count * q <= D and (2 * count + 1) * 2 * q <= n
            remaining = set(range(n))
            C = []
            while len(C) < 2 * q:
                x = min(remaining)
                C.append(x)
                remaining.discard(x)
                for j in shifts:
                    remaining.discard((x + j) % n)
                    remaining.discard((x - j) % n)
            A, B = set(C[:q]), set(C[q:])
            R = {(x + e * j) % n for x in C for j in shifts for e in (-1, 1)}
            assert not R & set(C) and len(R) <= 4 * count * q
            for x in range(n):
                if len(R) == D:
                    break
                if x not in C:
                    R.add(x)
            W = set(range(n)) - A - B - R
            colors = [0 if x in R else 1 if x in A else 2 if x in B else 3 for x in range(n)]
            assert all(
                colors[x] == 0
                or colors[(x + j) % n] == 0
                or (colors[x], colors[(x + j) % n]) in ((1, 2), (2, 1), (3, 3))
                for x in range(n)
                for j in shifts
            )
            if polynomial_checks < 12:
                check_polynomial_partition(BLS, n, A, B, R, W, shifts)
                polynomial_checks += 1
            designs += 1
    emit(
        test="partition_boundaries",
        minimal_degree_interval_instances=intervals,
        all_greedy_rotation_designs=designs,
        actual_prime_polynomial_checks=polynomial_checks,
    )


def quadratic_basis(m):
    basis = [(1 << (1 << m)) - 1]
    basis += [sum(1 << x for x in range(1 << m) if (x >> j) & 1) for j in range(m)]
    basis += [
        sum(1 << x for x in range(1 << m) if (x >> i) & 1 and (x >> j) & 1)
        for i in range(m)
        for j in range(i + 1, m)
    ]
    return basis


def direct_quad(coeff, m, x):
    out = coeff & 1
    j = 1
    for i in range(m):
        out ^= ((coeff >> j) & 1) * ((x >> i) & 1)
        j += 1
    for i in range(m):
        for k in range(i + 1, m):
            out ^= ((coeff >> j) & 1) * ((x >> i) & 1) * ((x >> k) & 1)
            j += 1
    return out


def walsh_quad(c, lin, pairs):
    """Independent exact sum of (-1)^Q, eliminating one coupled pair."""
    m = len(lin)
    if not pairs:
        return 0 if any(lin) else (-1 if c else 1) * (1 << m)
    i, j = next(iter(pairs))
    keep = [k for k in range(m) if k not in (i, j)]
    a = [int(tuple(sorted((i, k))) in pairs) for k in keep]
    b = [int(tuple(sorted((j, k))) in pairs) for k in keep]
    new_c = c ^ (lin[i] & lin[j])
    new_l = [lin[k] ^ (lin[i] & b[r]) ^ (lin[j] & a[r]) ^ (a[r] & b[r]) for r, k in enumerate(keep)]
    new_p = set()
    for r, k in enumerate(keep):
        for s, l in enumerate(keep[r + 1 :], r + 1):
            bit = int((k, l) in pairs) ^ (a[r] & b[s]) ^ (a[s] & b[r])
            if bit:
                new_p.add((r, s))
    return 2 * walsh_quad(new_c, new_l, new_p)


def unpack(coeff, m):
    c = coeff & 1
    lin = [(coeff >> (1 + j)) & 1 for j in range(m)]
    pairs = set()
    at = m + 1
    for i in range(m):
        for j in range(i + 1, m):
            if (coeff >> at) & 1:
                pairs.add((i, j))
            at += 1
    return c, lin, pairs


def quadratic_controls():
    total = 0
    for m in range(2, 7):
        basis = quadratic_basis(m)
        word = 0
        minimum = 1 << m
        for j in range(1, 1 << len(basis)):
            word ^= basis[(j & -j).bit_length() - 1]
            w = word.bit_count()
            assert w >= 1 << (m - 2)
            minimum = min(minimum, w)
        assert minimum == 1 << (m - 2)
        total += (1 << len(basis)) - 1
    rng = random.Random(285)
    for m in range(2, 9):
        dim = 1 + m + m * (m - 1) // 2
        for _ in range(100):
            c = rng.randrange(1 << dim)
            direct = sum(direct_quad(c, m, x) for x in range(1 << m))
            fast = ((1 << m) - walsh_quad(*unpack(c, m))) // 2
            assert direct == fast
    for _ in range(1000):
        coeff = rng.randrange(1, 1 << 407)
        w = ((1 << 28) - walsh_quad(*unpack(coeff, 28))) // 2
        assert w >= 1 << 26
    emit(
        test="quadratic_support_family",
        complete_small_tables=total,
        independent_direct_weight_checks=700,
        production_weight_checks=1000,
        production_family_dimension=407,
        production_minimum_weight=2**26,
        production_family_count="2^407; written proof, not enumeration",
    )


def production():
    n, D = 2**30, 2**29 - 1
    for label, p, t, s in TARGETS:
        q = t - D
        assert (s - 1) * t > s * D
        assert (s - 2) * t <= (s - 1) * D
        # One fewer rotation: b equals s.
        b = s
        assert (b - 2) * q + b <= D and D + 2 * q < n
        root_padding = D - ((b - 2) * q + b)
        assert b * q + b < n
        arbitrary = 10 if label == "BLS" else 3
        assert 4 * arbitrary * q <= D
        assert (2 * arbitrary + 1) * 2 * q <= n
        # The 28-variable quadratic graph supports fit on the actual index set.
        assert 0 <= t - 2**28 and t + 2**28 <= n
        assert t - 2**26 <= D and p // 2**128 < 2**128 < 2**407
        emit(
            test="production",
            field=label,
            agreements=t,
            degree=D,
            exact_consecutive_rotations_for_injectivity=s,
            full_norm_alias_rotations=s - 1,
            exclusive_hits_each=q,
            alias_root_padding=root_padding,
            alias_common_errors=n - D - 2 * q,
            any_rotation_set_fails_through=arbitrary,
            abstract_support_patterns="2^407",
            actual_global_safety=False,
        )
    M = 151648842985126888711886306397866842677
    B = BLS // 2**128
    assert 984 * B < 1000 * M < 1000 * B
    emit(
        test="prior_actual_population_transfer",
        known_list_lower_bound=M,
        budget=B,
        rotations=44,
        scope="prior frozen written palette witness; new injection theorem transfers its count",
    )


def main():
    support_checks()
    polynomial_controls()
    graph_design_controls()
    partition_boundary_controls()
    quadratic_controls()
    production()
    emit(result="PASS", unrestricted_list_safety_proved=False)


if __name__ == "__main__":
    main()
