#!/usr/bin/env python3
"""Exact checks for dyadic-norm-carry-fibres.md. No floating-point arithmetic.

The polynomial checks use the dyadic norm arithmetic library. Division and
derivatives below are independent additions. The production population is replayed
from the existing pole-palette recurrence, then lifted by X -> X^2.
Small-field enumeration tests identities and bounds, not production safety.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import json

from probe_dyadic_norm_envelope import (
    P1,
    P2,
    BLS,
    add,
    sub,
    mul,
    mono,
    norm,
    ev,
    trim,
    glue,
    direct_norm,
    primitive_root,
    interpolate,
    locator,
    rank,
)
from sponsor_ceilings.pole_palette import histogram, best, small_control


def emit(**kw):
    print(json.dumps(kw), flush=True)


def divmod_poly(a, b, p):
    """Ordinary long division; does not use cyclic coefficient reduction."""
    assert b
    r = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while r and len(r) >= len(b):
        j = len(r) - len(b)
        v = r[-1] * inv % p
        q[j] = v
        for i, c in enumerate(b):
            r[i + j] = (r[i + j] - v * c) % p
        while r and r[-1] == 0:
            r.pop()
    q, r = trim(q), trim(r)
    assert add(mul(b, q, p), r, p) == a
    assert len(r) < len(b)
    return q, r


def derivative(a, p):
    return trim(i * a[i] % p for i in range(1, len(a)))


def hasse_eval(a, order, y, p):
    return sum(comb(i, order) * a[i] * pow(y, i - order, p) for i in range(order, len(a))) % p


def check_message(u, v, e, o, xs, p):
    m = len(xs)
    ys = [x * x % p for x in xs]
    D = sub(mono(m), (1,), p)
    a, b = sub(u, e, p), sub(v, o, p)
    nn = norm(a, b, p)
    assert nn == direct_norm(glue(a, b), p)
    carry, reduced = divmod_poly(nn, D, p)
    baseline, _ = divmod_poly(norm(u, v, p), D, p)
    change = sub(carry, baseline, p)
    linear = sub(
        tuple(2 * c % p for c in mul(mono(1), mul(v, o, p), p)),
        tuple(2 * c % p for c in mul(u, e, p)),
        p,
    )
    assert change == divmod_poly(linear, D, p)[0]
    dr, dd = derivative(reduced, p), derivative(D, p)
    zs = [ev(reduced, y, p) == 0 for y in ys]
    js = [z and ev(b, y, p) == 0 for z, y in zip(zs, ys)]
    for y, j in zip(ys, js):
        if j:
            assert ev(a, y, p) == 0
            assert ev(derivative(nn, p), y, p) == 0
            assert (ev(dr, y, p) + ev(dd, y, p) * ev(carry, y, p)) % p == 0
            second = 2 * (ev(derivative(a, p), y, p) ** 2 - y * ev(derivative(b, p), y, p) ** 2) % p
            assert ev(derivative(derivative(nn, p), p), y, p) == second
    residual = glue(a, b)
    hits = sum(ev(residual, x, p) == 0 for x in xs + [-x % p for x in xs])
    assert hits == sum(zs) + sum(js)
    return reduced, b, carry, hits, sum(js)


def actual_prime_controls():
    rng = Random(2802)
    checked = aliases = rank_tests = jet_tests = 0
    for label, p in [("P1", P1), ("P2", P2), ("BLS", BLS)]:
        m, n = 32, 64
        g = primitive_root(p, n)
        xs = [pow(g, i, p) for i in range(m)]
        ys = [x * x % p for x in xs]
        D = sub(mono(m), (1,), p)
        for rate in (2, 4, 8, 16):
            d = n // (2 * rate)
            for _ in range(24):
                u = trim(rng.randrange(p) for _ in range(m))
                v = trim(rng.randrange(p) for _ in range(m))
                e = trim(rng.randrange(p) for _ in range(d))
                o = trim(rng.randrange(p) for _ in range(d))
                check_message(u, v, e, o, xs, p)
                delta = sub(norm(sub(u, e, p), sub(v, o, p), p), norm(u, v, p), p)
                assert len(delta) <= m + d
                assert len(divmod_poly(delta, D, p)[0]) <= d
                checked += 1
            for b in range(d - 1):
                Q = locator(ys[: d - 1], p)
                J = locator(ys[:b], p)
                P = mul(locator(ys[d - 1 :], p), J, p)
                u = tuple(c * pow(2, -1, p) % p for c in add(P, Q, p))
                v = interpolate(ys, [ev(u, y, p) * pow(x, -1, p) % p for x, y in zip(xs, ys)], p)
                s0 = check_message(u, v, (), (), xs, p)
                s1 = check_message(u, v, Q, (), xs, p)
                assert s0[:2] == s1[:2] and s0[0] == ()
                assert s0[3:] == s1[3:] == (m + b, b)
                assert sub(s0[2], s1[2], p) == J
                assert s0[2] != s1[2]
                assert [ev(s0[2], y, p) for y in ys[:b]] == [0] * b
                assert [ev(s1[2], y, p) for y in ys[:b]] == [0] * b
                assert len(u) <= m and len(Q) <= d
                aliases += 1
        # A maximal-degree U need not supply independent derivative constraints.
        # This is a linear-rank test, not a high-agreement example.
        d = m // 2
        U = mono(m - 1)
        carries = [
            divmod_poly(tuple(-2 * c % p for c in mul(U, mono(i), p)), D, p)[0] for i in range(d)
        ]
        for c in range(1, d):
            rows = [[pow(y, i, p) for i in range(d)] for y in ys[:c]]
            rows += [[ev(C, y, p) for C in carries] for y in ys[:c]]
            assert rank(rows, p) == c + 1
            rank_tests += 1
            for order_count in range(1, min(6, d // c + 2)):
                jets = [
                    [comb(i, ell) * pow(y, i - ell, p) % p if i >= ell else 0 for i in range(d)]
                    for y in ys[:c]
                    for ell in range(order_count)
                ]
                assert rank(jets, p) == min(d, c * order_count)
                jet_tests += 1
        emit(test="actual_prime", field=label, status="PASS")
    return checked, aliases, rank_tests, jet_tests


def exhaustive_fibres():
    p, m, d = 17, 8, 4
    g = primitive_root(p, 16)
    xs = [pow(g, i, p) for i in range(m)]
    ys = [x * x % p for x in xs]
    # An actual three-member fibre at half rate, specific to characteristic 17.
    witness = None
    for ii in combinations(range(m), 3):
        rem = [j for j in range(m) if j not in ii]
        P = locator([ys[i] for i in ii], p)
        for jj in combinations(rem, 3):
            Q = locator([ys[j] for j in jj], p)
            kk = [j for j in rem if j not in jj]
            values = [ev(P, ys[k], p) * pow(ev(Q, ys[k], p), -1, p) % p for k in kk]
            if values[0] == values[1]:
                Q = tuple(values[0] * a % p for a in Q)
                witness = P, Q
                break
        if witness:
            break
    assert witness
    P, Q = witness
    vals = []
    for y in ys:
        v = {0, ev(P, y, p), ev(Q, y, p)}
        assert len(v) == 2
        vals.append(next(x for x in v if x) * pow(2, -1, p) % p)
    U = interpolate(ys, vals, p)
    V = interpolate(ys, [a * pow(x, -1, p) % p for a, x in zip(vals, xs)], p)
    D = sub(mono(m), (1,), p)
    total = states_checked = 0
    max_fibre = 0
    for label, u, v in [("three_member", U, V), ("even", U, ())]:
        groups = Counter()
        meta = {}
        for coeffs in product(range(p), repeat=d):
            e = trim(coeffs)
            nn = norm(sub(u, e, p), v, p)
            C, R = divmod_poly(nn, D, p)
            key = R  # the odd residual is fixed throughout this loop
            z = sum(ev(R, y, p) == 0 for y in ys)
            c = sum(ev(R, y, p) == ev(v, y, p) == 0 for y in ys)
            groups[key] += 1
            meta[key] = (z, c)
            if c:
                for y in ys:
                    if ev(R, y, p) == ev(v, y, p) == 0:
                        assert (
                            ev(derivative(R, p), y, p) + ev(derivative(D, p), y, p) * ev(C, y, p)
                        ) % p == 0
            total += 1
        for key, size in groups.items():
            z, c = meta[key]
            assert size * (m + c - 2 * (d - 1)) <= 2 * (m - d + 1)
            # Exact parity refinement: smallest sum of within-cell pair counts.
            balanced = (size // 2) * ((size - 1) // 2)
            assert (m - c) * balanced + c * size * (size - 1) // 2 <= size * (size - 1) // 2 * (
                d - 1
            )
            if label == "even" and z >= d:
                assert size == 1
            states_checked += 1
        max_fibre = max(max_fibre, max(groups.values()))
        if label == "three_member":
            assert groups[()] >= 3
        emit(
            test="exhaustive",
            field=p,
            m=m,
            d=d,
            receiver=label,
            messages=p**d,
            maximum_fibre=max(groups.values()),
        )
    return total, states_checked, max_fibre


def high_jet_alias_controls():
    checked = 0
    for label, p in [("P1", P1), ("P2", P2), ("BLS", BLS)]:
        for n, b, s in [(64, 1, 14), (64, 2, 7), (128, 1, 21), (128, 4, 6)]:
            m, d = n // 2, n // 4
            assert s * b <= d - 2
            g = primitive_root(p, n)
            xs = [pow(g, i, p) for i in range(m)]
            ys = [x * x % p for x in xs]
            Q = locator(ys[: d - 1], p)
            J = locator(ys[:b], p)
            Jpower = (1,)
            for _ in range(s):
                Jpower = mul(Jpower, J, p)
            P = mul(locator(ys[d - 1 :], p), Jpower, p)
            U = tuple(c * pow(2, -1, p) % p for c in add(P, Q, p))
            V = interpolate(ys, [ev(U, y, p) * pow(x, -1, p) % p for x, y in zip(xs, ys)], p)
            assert len(U) <= m and len(Q) <= d
            state0 = check_message(U, V, (), (), xs, p)
            state1 = check_message(U, V, Q, (), xs, p)
            assert state0[:2] == state1[:2] and state0[0] == ()
            assert state0[3:] == state1[3:] == (m + b, b)
            assert sub(state0[2], state1[2], p) == Jpower
            for y in ys[:b]:
                for ell in range(s):
                    assert hasse_eval(state0[2], ell, y, p) == hasse_eval(state1[2], ell, y, p)
                assert hasse_eval(state0[2], s, y, p) != hasse_eval(state1[2], s, y, p)
            checked += 1
        emit(test="high_carry_jet_aliases", field=label, cases=4, largest_jet_block=21)
    return checked


def pullback_controls():
    """Independent pointwise construction of a palette followed by squaring pullback."""
    checked = 0
    for label, p in [("P1", P1), ("P2", P2), ("BLS", BLS)]:
        s, h, n = 16, 16, 512
        g = primitive_root(p, n)
        a = g * g % p
        grid = [[pow(a, i + s * j, p) for j in range(h)] for i in range(s)]
        roots = [pow(row[0], h, p) for row in grid]
        groups = {}
        for support in combinations([j for j in range(s) if j not in (0, s // 2)], 10):
            P = locator([roots[j] for j in support], p)
            groups.setdefault((P[0], ev(P, 1, p)), []).append(P)
        family = max(groups.values(), key=len)
        assert len(family) > 1
        R = family[0]
        labels = sorted({ev(P, -1, p) for P in family})
        gain = h // len(labels)
        assert gain > 0
        H = locator(grid[0][:-1], p)
        center = {}
        for i, row in enumerate(grid):
            y = roots[i]
            for j, x in enumerate(row):
                if i == 0:
                    center[x] = 0
                else:
                    v = labels[j % len(labels)] if i == s // 2 else 0
                    center[x] = ev(H, x, p) * (ev(R, y, p) - v) * pow(y * (y - 1), -1, p) % p
        states = set()
        physical = [pow(g, i, p) for i in range(n)]
        for P in family:
            Q, remainder = divmod_poly(sub(R, P, p), (0, p - 1, 1), p)
            assert remainder == () and len(Q) <= 8
            assert (len(H) - 1) + h * max(0, len(Q) - 1) < n // 4
            word = {x: ev(H, x, p) * ev(Q, pow(x, h, p), p) % p for x in center}
            hits = sum(word[x] == center[x] for x in center)
            lifted_hits = sum(word[x * x % p] == center[x * x % p] for x in physical)
            assert hits >= 11 * h - 1 + gain and lifted_hits == 2 * hits
            assert lifted_hits >= n // 2
            state = tuple((center[x] - word[x]) ** 2 % p for x in center)
            assert state not in states
            states.add(state)
            checked += 1
        emit(
            test="pointwise_palette_pullback",
            field=label,
            n=n,
            list_size=len(family),
            guaranteed_agreements=2 * (11 * h - 1 + gain),
            distinct_states=len(states),
        )
    return checked


def production():
    n, m, d = 2**30, 2**29, 2**28
    for label, ceiling, expected in [
        ("P1", 494925579, 12),
        ("P2", 494927053, 12),
        ("BLS", 524287870, 42),
    ]:
        t = n - ceiling + 1
        c = t - m
        cap = 2 * (m - d + 1) // (m + c - 2 * (d - 1))
        assert cap == expected and 0 <= c <= d - 2
        jets = d // c
        assert jets == (21 if label == "BLS" else 6)
        assert jets * c <= d - 2 < (jets + 1) * c
        assert d <= (jets + 1) * c
        assert 3 * (d - 1) < m + (jets + 1) * c
        emit(
            test="common_state_cap",
            field=label,
            predecessor_agreements=t,
            doublets_at_least=c,
            cap=cap,
            global_list_bound=False,
            arbitrary_jet_orders_at_minimal_doublets=jets,
            remaining_dimension_per_part=d - jets * c,
            cap_after_retaining_these_carry_jets=2,
            two_message_alias_at_production_parameters=True,
        )
    for rate in (4, 8, 16):
        dd = n // (2 * rate)
        assert 3 * (dd - 1) < m
    # Replay the existing production construction's count; do not assume it.
    counts = histogram(6, 5, 130, 7)
    assert sum(counts.values()) == 8213445 and len(counts) == 11306
    B = BLS // 2**128
    K, population = best(counts, 256 * B)
    assert (K, population) == (15981, 39450243506692381201180188937362166646904)
    minimum_list = (population + 255) // 256
    assert minimum_list > B
    h = 2**21  # construct on mu_(n/2), then lift by X^2
    gain = h // (2 * K)
    hits = 2 * (131 * h - 1 + gain)
    assert gain == 65 and hits == 549453952
    assert n - hits == 524287872 and n - 524287870 + 1 - hits == 3
    emit(
        test="even_pullback_barrier",
        field="BLS",
        list_at_least=minimum_list,
        budget=B,
        agreements=hits,
        errors=n - hits,
        distinct_norm_states_at_least=minimum_list,
        deficit_from_ceiling_predecessor=3,
        scope="written polynomial construction plus replayed existing palette count; no new cutoff",
    )
    # At the actual predecessor, use a smaller palette and two more hits per pair.
    gain = 67
    selected = h // (2 * gain)
    remaining, population = selected, 0
    for weight, count in sorted(counts.items(), reverse=True):
        take = min(count, remaining)
        population += take * weight
        remaining -= take
        if remaining == 0:
            break
    assert remaining == 0 and selected == 15650
    assert population == 38822103804192483510242894437853911725176
    # Independent threshold calculation of the same top-K sum.
    lo, hi = 0, max(counts) + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if sum(c for w, c in counts.items() if w >= mid) >= selected:
            lo = mid
        else:
            hi = mid
    cutoff = lo
    bigger_count = sum(c for w, c in counts.items() if w > cutoff)
    assert bigger_count < selected <= bigger_count + counts[cutoff]
    threshold_total = sum(w * c for w, c in counts.items() if w > cutoff)
    threshold_total += (selected - bigger_count) * cutoff
    assert threshold_total == population
    minimum_list = (population + 255) // 256
    assert minimum_list == 151648842985126888711886306397866842677
    assert 984 * B < 1000 * minimum_list < 1000 * B
    hits = 2 * (131 * h - 1 + gain)
    assert hits == 549453956 and hits > n - 524287870 + 1
    assert 2 * minimum_list > B
    emit(
        test="actual_predecessor_state_obstruction",
        field="BLS",
        agreements=hits,
        required_agreements=n - 524287870 + 1,
        list_and_distinct_norm_states_at_least=minimum_list,
        budget=B,
        exceeds_984_per_thousand_of_budget=True,
        uniform_42_per_state_budget_test_impossible=True,
        uniform_two_per_jet_state_budget_test_impossible=True,
        scope="not an over-budget list; doublet-dependent fiber prices remain necessary",
    )


def main():
    tests, aliases, ranks, jets = actual_prime_controls()
    messages, states, maximum = exhaustive_fibres()
    high_aliases = high_jet_alias_controls()
    pullbacks = pullback_controls()
    small_control()
    production()
    emit(
        status="PASS",
        actual_prime_messages=tests,
        carry_aliases=aliases,
        rank_tests=ranks,
        jet_rank_tests=jets,
        exhaustive_messages=messages,
        exhaustive_states=states,
        pullback_messages=pullbacks,
        small_field_maximum_fibre=maximum,
        high_carry_jet_aliases=high_aliases,
        claim="common-state bound and derivative barrier only",
    )


if __name__ == "__main__":
    main()
