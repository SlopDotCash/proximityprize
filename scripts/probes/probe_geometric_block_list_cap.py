#!/usr/bin/env python3
"""Exact controls for geometric locator ranks and missing-block list caps.

The characteristic-uniform proofs are in geometric-block-list-cap.md. These
finite computations independently check the original message equations; they
are not a production enumeration or a characteristic-transfer argument.
Basic modular polynomial routines follow probe_geometric_block_compatibility.py, while the
rank formula, dual checks and simultaneous-message checks are new here.
"""

import json
import random
from itertools import combinations

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)
TARGETS = (("P1", 578816246), ("P2", 578814772), ("BLS", 549453955))


def emit(**data):
    print(json.dumps(data, sort_keys=True), flush=True)


def mul(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return c


def ev(a, x, p):
    y = 0
    for c in reversed(a):
        y = (x * y + c) % p
    return y


def root(p, n):
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("missing root")


def locator(s, b, z, p):
    a = [1]
    for j in range(b):
        a = mul(a, [-pow(z, s + j, p) % p, 1], p)
    return a


def rref(a, p):
    a = [row[:] for row in a]
    pivots = []
    for j in range(len(a[0])):
        r = len(pivots)
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for k in range(len(a)):
            if k != r and a[k][j]:
                v = a[k][j]
                a[k] = [(x - v * y) % p for x, y in zip(a[k], a[r])]
        pivots.append(j)
        if len(pivots) == len(a):
            break
    return a, pivots


def rank(a, p):
    return len(rref(a, p)[1])


def kernel_vector(a, p):
    rr, piv = rref(a, p)
    j = next(j for j in range(len(a[0])) if j not in piv)
    v = [0] * len(a[0])
    v[j] = 1
    for i, k in enumerate(piv):
        v[k] = -rr[i][j] % p
    assert all(sum(x * y for x, y in zip(row, v)) % p == 0 for row in a)
    return v


def coefficient_matrix(blocks, M, z, p):
    cols = []
    for s, b in blocks:
        P = locator(s, b, z, p)
        for j in range(M - b + 1):
            cols.append([0] * j + P + [0] * (M - b - j))
    return [list(row) for row in zip(*cols)]


def rank_controls():
    rng = random.Random(2807)
    ranks = basis_checks = recurrences = 0
    # Include overlap, containment, unequal lengths and wrap around the cycle.
    for p, n in ((17, 16), (97, 32), (193, 64), *((p, 64) for p in PRIMES)):
        z = root(p, n)
        for M in range(1, min(n, 25)):
            Q = locator(0, M, z, p)
            assert all(Q)
            for k in range(1, M + 1):
                assert (
                    (pow(z, k, p) - pow(z, M + 1, p)) * Q[k - 1]
                    - pow(z, M, p) * (pow(z, k, p) - 1) * Q[k]
                ) % p == 0
                recurrences += 1
            for _ in range(4):
                blocks = [
                    (rng.randrange(n), rng.randrange(1, M + 1)) for _ in range(rng.randrange(1, 6))
                ]
                T = {(s - j) % n for s, b in blocks for j in range(M - b + 1)}
                A = coefficient_matrix(blocks, M, z, p)
                assert rank(A, p) == min(M + 1, len(T)), (p, n, M, blocks)
                ranks += 1
                s, b = blocks[0]
                e = M - b
                P = locator(s, b, z, p)
                cofs = []
                for j in range(e + 1):
                    left = locator(s - j, j, z, p)
                    right = locator(s + b, e - j, z, p)
                    R = mul(left, right, p)
                    assert mul(P, R, p) == locator(s - j, M, z, p)
                    cofs.append(R)
                assert rank([list(row) for row in zip(*cofs)], p) == e + 1
                # Independent triangular diagonal check, without elimination.
                for r in range(1, e + 1):
                    x = pow(z, s - r, p)
                    assert ev(cofs[r - 1], x, p) != 0
                    assert all(ev(cofs[j], x, p) == 0 for j in range(r, e + 1))
                basis_checks += 1
        # At the order the coefficient guard fails, even at actual primes.
        Q = locator(0, n, z, p)
        assert Q == [p - 1] + [0] * (n - 1) + [1]
        rotations = [[Q[j] * pow(a, j, p) % p for a in range(1, n + 2)] for j in range(n + 1)]
        assert rank(rotations, p) <= 2
    emit(
        test="unequal_overlapping_interval_rank",
        matrices=ranks,
        independent_basis_checks=basis_checks,
        coefficient_recurrences=recurrences,
        order_guard_failures=6,
    )


def message_matrix(m, b, g, selected, z, p):
    """Original pairwise equality equations, with the first message fixed at 0.

    On block i every selected message other than i must equal one common
    receiver value. The remaining unknowns are actual message coefficients.
    """
    d = (m - 1) * b - g
    q = len(selected)
    A = []
    for i in range(m):
        hit = [j for j, label in enumerate(selected) if label != i]
        if len(hit) < 2:
            continue
        for exponent in range(i * b, (i + 1) * b):
            x = pow(z, exponent, p)
            v = [pow(x, k, p) for k in range(d + 1)]
            for j in hit[1:]:
                row = [0] * ((q - 1) * (d + 1))
                for index, sign in ((j, 1), (hit[0], -1)):
                    if index:
                        for k in range(d + 1):
                            row[(index - 1) * (d + 1) + k] = sign * v[k] % p
                A.append(row)
    return A, d


def direct_dimension_controls():
    counts = dual_checks = 0
    for p, n in ((17, 16), (97, 32), (193, 64), *((p, 64) for p in PRIMES)):
        z = root(p, n)
        for m in range(3, 7):
            for b in range(2, min(n // m, 7) + 1):
                for g in range(2, b + 1):
                    for q in sorted({2, m - 1, m}):
                        A, d = message_matrix(m, b, g, list(range(q)), z, p)
                        nullity = (q - 1) * (d + 1) - rank(A, p)
                        expected = max(0, b - (q - 1) * (g - 1))
                        assert nullity == expected, (p, m, b, g, q, nullity)
                        counts += 1
                        # A separate dual computation of shortened RS checks.
                        N = m * b
                        M = N - d - 2
                        xs = [pow(z, i, p) for i in range(N)]
                        weights = []
                        for i, x in enumerate(xs):
                            v = 1
                            for j, y in enumerate(xs):
                                if i != j:
                                    v = v * (x - y) % p
                            weights.append(pow(v, -1, p))
                        dual = [
                            [weights[i] * pow(xs[i], k, p) % p for i in range(N)]
                            for k in range(M + 1)
                        ]
                        for row in dual:
                            for k in (0, d // 2, d):
                                assert sum(row[i] * pow(xs[i], k, p) for i in range(N)) % p == 0
                        dual_checks += 3 * len(dual)
    emit(
        test="original_message_equations",
        exact_nullities=counts,
        independent_dual_orthogonality_checks=dual_checks,
    )


def receiver_controls():
    witnesses = forbidden = proper = hits_checked = 0
    for p in PRIMES:
        n = 128
        z = root(p, n)
        D = n // 2 - 1
        for m in (4, 5, 6, 7):
            g = 2
            b0 = (m - 1) * (g - 1)
            for b in (b0, b0 + 1):
                c = D + g - (m - 1) * b
                assert c >= 0 and c + m * b <= n
                core = locator(m * b, c, z, p)
                A, d = message_matrix(m, b, g, list(range(m)), z, p)
                if b == b0:
                    assert rank(A, p) == (m - 1) * (d + 1)
                    forbidden += 1
                    # Every maximal proper subset is separately realizable.
                    selections = [list(J) for J in combinations(range(m), m - 1)]
                else:
                    assert (m - 1) * (d + 1) - rank(A, p) == 1
                    selections = [list(range(m))]
                for selected in selections:
                    q = len(selected)
                    AA, dd = message_matrix(m, b, g, selected, z, p)
                    v = kernel_vector(AA, p)
                    fs = [[0]] + [v[j * (dd + 1) : (j + 1) * (dd + 1)] for j in range(q - 1)]
                    fs = [mul(f, core, p) for f in fs]
                    assert all(len(f) - 1 <= D for f in fs)
                    assert len({tuple(f) for f in fs}) == q
                    u = {}
                    for exponent in range(m * b + c):
                        x = pow(z, exponent, p)
                        i = exponent // b if exponent < m * b else None
                        values = [ev(f, x, p) for label, f in zip(selected, fs) if label != i]
                        assert values and len(set(values)) == 1
                        u[exponent] = values[0]
                    for label, f in zip(selected, fs):
                        prescribed = [i for i in range(m * b + c) if i // b != label or i >= m * b]
                        assert len(prescribed) == D + g
                        for exponent in prescribed:
                            assert ev(f, pow(z, exponent, p), p) == u[exponent]
                            hits_checked += 1
                    # Affine independence is a further check on actual messages.
                    coeffs = [[f[k] if k < len(f) else 0 for k in range(D + 1)] for f in fs[1:]]
                    assert rank(coeffs, p) == q - 1
                    witnesses += 1
                    proper += q < m
    emit(
        test="actual_prime_receiver_constructions",
        distinct_message_families=witnesses,
        forbidden_full_families=forbidden,
        maximal_proper_families=proper,
        marked_hits_checked=hits_checked,
    )


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    c = [0] * max(len(a), len(b))
    for j, x in enumerate(a):
        c[j] += x
    for j, x in enumerate(b):
        c[j] += x
    return trim([x % p for x in c])


def interpolate(xs, ys, p):
    P, basis = [0], [1]
    for x, y in zip(xs, ys):
        c = (y - ev(P, x, p)) * pow(ev(basis, x, p), -1, p) % p
        P = add(P, [c * v % p for v in basis], p)
        basis = mul(basis, [-x % p, 1], p)
    return trim(P)


def interval_equations(H, D, z, p):
    q = len(H)
    A = []
    for i, j in combinations(range(q), 2):
        for exponent in H[i] & H[j]:
            x = pow(z, exponent, p)
            row = [0] * ((q - 1) * (D + 1))
            for index, sign in ((i, 1), (j, -1)):
                if index:
                    for k in range(D + 1):
                        row[(index - 1) * (D + 1) + k] = sign * pow(x, k, p) % p
            A.append(row)
    return A


def interval_list_controls():
    excluded = witnesses = decoded = 0
    for p in (97, *PRIMES):
        n, D, t = 16, 7, 10
        z = root(p, n)
        g = t - D
        L = (n - D - 2) // (g - 1)
        for starts in combinations(range(n), L + 1):
            gaps = [starts[j + 1] - starts[j] for j in range(L)] + [n + starts[0] - starts[-1]]
            if min(gaps) < g:
                continue
            H = [set(range(n)) - {(s + j) % n for j in range(n - t)} for s in starts]
            A = interval_equations(H, D, z, p)
            assert rank(A, p) == L * (D + 1)
            excluded += 1
    for p in PRIMES:
        for n, g in ((32, 7), (64, 10), (128, 14)):
            D = n // 2 - 1
            t = D + g
            e = n - t
            L = (n - D - 2) // (g - 1)
            span = (L - 1) * g
            assert span < e and span <= t and p > L
            z = root(p, n)
            xs = [pow(z, j, p) for j in range(n)]
            H = [set(range(n)) - set(range(i * g, i * g + e)) for i in range(L)]
            fs = [[0]]
            for i in range(1, L):
                J = H[i - 1] & H[i]
                assert len(J) == D
                A = [1]
                for j in sorted(J):
                    A = mul(A, [-xs[j] % p, 1], p)
                fs.append(add(fs[-1], A, p))
                assert fs[-1][-1] == i
            u = []
            for j in range(n):
                values = [ev(f, xs[j], p) for h, f in zip(H, fs) if j in h]
                assert len(set(values)) <= 1
                u.append(values[0] if values else 0)
            found = set()
            # Independently decode every cyclic interval, without using the
            # construction's chosen message coefficients or its start points.
            for s in range(n):
                J = [(s + j) % n for j in range(t)]
                f = interpolate([xs[j] for j in J[: D + 1]], [u[j] for j in J[: D + 1]], p)
                if all(ev(f, xs[j], p) == u[j] for j in J):
                    found.add(tuple(f))
                decoded += 1
            assert found == {tuple(f) for f in fs} and len(found) == L
            witnesses += 1
    emit(
        test="consecutive_hit_actual_lists",
        over_cap_systems_excluded=excluded,
        actual_prime_sharp_receivers=witnesses,
        independently_decoded_intervals=decoded,
    )


def production():
    n = 2**30
    D = n // 2 - 1
    rows = []
    interval_rows = []
    for name, t in TARGETS:
        g = t - D
        h, e = n - D - 1, n - t
        cap = (h - 1) // (g - 1)
        span = (cap - 1) * g
        assert cap * (g - 1) < h <= (cap + 1) * (g - 1)
        assert span < e and span <= t
        interval_rows.append(
            dict(
                field=name,
                hits=t,
                sharp_fixed_rotation_cap=cap,
                dual_slack=h - cap * (g - 1),
                common_errors=e - span,
                all_primitive_orders_upper=cap * (n // 4),
            )
        )
        for m in range(3, 20):
            b = (m - 1) * (g - 1)
            c = t - (m - 1) * b
            if c - (m - 1) < 0 or t + b + 1 > n:
                continue
            assert 2 <= g <= b + 1
            assert b + g - 2 < n
            assert c + (m - 1) * b == t
            assert c + (m - 2) * b <= D
            assert b - (m - 1) * (g - 1) == 0
            assert b + 1 - (m - 1) * (g - 1) == 1
            assert all(b - (q - 1) * (g - 1) > 0 for q in range(2, m))
            triple_survives = 3 * b <= 2 * (2 * b - g) - 2
            assert triple_survives == (m >= 4)
            rows.append(
                dict(
                    field=name,
                    messages=m,
                    forbidden_block=b,
                    core=c,
                    pair_intersection=t - b,
                    compatible_next_block=b + 1,
                    compatible_next_core=c - (m - 1),
                    sharp_local_list_cap=m - 1,
                    dual_dimension=b + g - 1,
                    all_rotations_triple_budget=triple_survives,
                )
            )
    assert [r["messages"] for r in rows if r["field"] == "BLS"] == [3, 4, 5, 6, 7]
    emit(test="production_consecutive_hit_caps", rows=interval_rows)
    emit(
        test="production_symbolic_substitutions",
        n=n,
        degree=D,
        rows=rows,
        limitation="No production matrix enumeration and no unrestricted list or MCA cutoff",
    )


if __name__ == "__main__":
    rank_controls()
    direct_dimension_controls()
    receiver_controls()
    interval_list_controls()
    production()
    emit(status="PASS", arithmetic="exact modular integers; Python standard library")
