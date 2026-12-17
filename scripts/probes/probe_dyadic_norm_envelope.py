#!/usr/bin/env python3
"""Exact replay for DyadicNormEnvelopeBarrier. No floating point or external packages.

Checks polynomial identities against direct multiplication in the original variable,
then compares coefficient-space and evaluation-space ranks at the two named primes
and BLS. Exhaustive small controls test the corrected (full norm, odd residual) state.
Production results are symbolic dimension certificates, not enumerated lists.
"""

from collections import Counter
from itertools import product
import json

P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b, p):
    return trim(
        ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
        for i in range(max(len(a), len(b)))
    )


def neg(a, p):
    return tuple(-x % p for x in a)


def sub(a, b, p):
    return add(a, neg(b, p), p)


def mul(a, b, p):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return trim(out)


def mono(i, c=1):
    return (0,) * i + (c,)


def shift(a):
    return (0,) + a if a else ()


def norm(a, b, p):
    return sub(mul(a, a, p), shift(mul(b, b, p)), p)


def delta(u, v, e, o, p):
    return sub(norm(sub(u, e, p), sub(v, o, p), p), norm(u, v, p), p)


def ev(a, x, p):
    value = 0
    for c in reversed(a):
        value = (value * x + c) % p
    return value


def glue(a, b):
    out = [0] * max(2 * len(a), 2 * len(b))
    out[0 : 2 * len(a) : 2] = a
    out[1 : 2 * len(b) : 2] = b
    return trim(out)


def direct_norm(residual, p):
    """Independent route: multiply R(X) by R(-X), then extract even coefficients."""
    reflected = tuple(c if i % 2 == 0 else -c % p for i, c in enumerate(residual))
    prod = mul(residual, reflected, p)
    assert all(c == 0 for c in prod[1::2])
    return trim(prod[0::2])


def primitive_root(p, n):
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    a = 2
    while True:
        g = pow(a, (p - 1) // n, p)
        if pow(g, n // 2, p) == p - 1:
            assert pow(g, n, p) == 1
            return g
        a += 1


def rank(rows, p):
    """Incremental exact Gaussian elimination; keeps at most width rows."""
    basis = {}
    for row in rows:
        row = [x % p for x in row]
        for j in sorted(basis):
            if row[j]:
                c = row[j]
                row = [(a - c * b) % p for a, b in zip(row, basis[j])]
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            inv = pow(row[pivot], -1, p)
            basis[pivot] = [x * inv % p for x in row]
    return len(basis)


def sparse_family(d, p):
    for j in range(d):
        for sign in (1, p - 1):
            yield mono(j, sign), ()
            yield (), mono(j, sign)


def rank_controls():
    rows_checked = 0
    for label, p in (("P1", P1), ("P2", P2), ("BLS", BLS)):
        g = primitive_root(p, 64)
        nodes = [pow(g, 2 * i, p) for i in range(32)]
        assert len(set(nodes)) == 32
        for rate in (2, 4, 8, 16):
            d = 64 // (2 * rate)
            u, v = ((), ()) if rate == 2 else (mono(2 * d), mono(3 * d - 1))
            receiver = glue(u, v)
            assert len(receiver) <= 64
            deltas = []
            for e, o in sparse_family(d, p):
                r = sub(receiver, glue(e, o), p)
                assert norm(sub(u, e, p), sub(v, o, p), p) == direct_norm(r, p)
                deltas.append(delta(u, v, e, o, p))
            width = max(map(len, deltas))
            coefficient_rank = rank((a + (0,) * (width - len(a)) for a in deltas), p)
            evaluation_rank = rank(([ev(a, y, p) for y in nodes] for a in deltas), p)
            target = 2 * d if rate == 2 else 4 * d
            assert coefficient_rank == target
            assert evaluation_rank == min(target, 32)
            rows_checked += len(deltas)
            print(
                json.dumps(
                    dict(
                        test="rank",
                        field=label,
                        n=64,
                        rate=f"1/{rate}",
                        coefficient_rank=coefficient_rank,
                        quotient_rank=evaluation_rank,
                    )
                )
            )
    return rows_checked


def exhaustive_state_controls():
    p, d = 17, 2
    # A third fixture is a quarter-rate alias with a high even received part.
    ga = primitive_root(p, 16)
    xa = [pow(ga, i, p) for i in range(8)]
    ya = [x * x % p for x in xa]
    qa, pa = locator(ya[:1], p), locator(ya[1:], p)
    ua = tuple(c * pow(2, -1, p) % p for c in add(pa, qa, p))
    va = interpolate(ya, [ev(ua, y, p) * pow(x, -1, p) % p for x, y in zip(xa, ya)], p)
    seen_messages = 0
    for label, n, u, v in [
        ("high_even", 8, mono(2), mono(3)),
        ("low_even", 8, (1,), mono(3)),
        ("alias_quarter", 16, ua, va),
    ]:
        g = primitive_root(p, n)
        xs = [pow(g, i, p) for i in range(n // 2)]
        nodes = [x * x % p for x in xs]
        assert len(set(nodes)) == n // 2
        states = Counter()
        reduced_states = Counter()
        direct_hist = Counter()
        folded_hist = Counter()
        receiver = glue(u, v)
        for coeffs in product(range(p), repeat=2 * d):
            e, o = trim(coeffs[:d]), trim(coeffs[d:])
            a, b = sub(u, e, p), sub(v, o, p)
            nn = norm(a, b, p)
            residual = sub(receiver, glue(e, o), p)
            assert nn == direct_norm(residual, p)
            hits = sum(ev(residual, x, p) == 0 for x in xs)
            hits += sum(ev(residual, -x % p, p) == 0 for x in xs)
            folded_hits = sum(ev(nn, y, p) == 0 for y in nodes)
            folded_hits += sum(ev(nn, y, p) == ev(b, y, p) == 0 for y in nodes)
            assert hits == folded_hits
            direct_hist[hits] += 1
            folded_hist[folded_hits] += 1
            states[nn, b] += 1
            reduced_states[tuple(ev(nn, y, p) for y in nodes), b] += 1
            seen_messages += 1
        assert direct_hist == folded_hist
        assert max(states.values()) == (2 if label == "low_even" else 1)
        assert 3 * (d - 1) < len(nodes)
        assert max(reduced_states.values()) <= 2
        if label == "alias_quarter":
            assert max(reduced_states.values()) == 2
        print(
            json.dumps(
                dict(
                    test="exhaustive",
                    field=17,
                    n=n,
                    k=2 * d,
                    center=label,
                    messages=p ** (2 * d),
                    full_state_max=max(states.values()),
                    reduced_state_max=max(reduced_states.values()),
                    agreement_histogram=dict(sorted(direct_hist.items())),
                )
            )
        )
    return seen_messages


def locator(nodes, p):
    out = (1,)
    for x in nodes:
        out = mul(out, (-x % p, 1), p)
    return out


def interpolate(nodes, values, p):
    result = ()
    for i, (x, value) in enumerate(zip(nodes, values)):
        others = nodes[:i] + nodes[i + 1 :]
        basis = locator(others, p)
        factor = value * pow(ev(basis, x, p), -1, p) % p
        result = add(result, tuple(c * factor % p for c in basis), p)
    assert [ev(result, x, p) for x in nodes] == values
    return result


def norm_alias_controls():
    checked = 0
    n, m = 64, 32
    for label, p in [("P1", P1), ("P2", P2), ("BLS", BLS)]:
        g = primitive_root(p, n)
        xs = [pow(g, i, p) for i in range(m)]
        ys = [x * x % p for x in xs]
        full_domain = xs + [-x % p for x in xs]
        assert len(set(full_domain)) == n
        grid = sub(mono(m), (1,), p)
        for rate in (2, 4, 8, 16):
            d = n // (2 * rate)
            for b in sorted({0, d - 2}):
                a = d - 1
                qpoly = locator(ys[:a], p)
                jpoly = locator(ys[:b], p)
                ppoly = mul(locator(ys[a:], p), jpoly, p)
                assert mul(ppoly, qpoly, p) == mul(grid, jpoly, p)
                u = tuple(c * pow(2, -1, p) % p for c in add(ppoly, qpoly, p))
                v = interpolate(ys, [ev(u, y, p) * pow(x, -1, p) % p for x, y in zip(xs, ys)], p)
                center = glue(u, v)
                message0, message1 = (), glue(qpoly, ())
                assert len(center) <= n and len(message1) <= 2 * d
                r0, r1 = center, sub(center, message1, p)
                nn0, nn1 = direct_norm(r0, p), direct_norm(r1, p)
                assert nn0 != nn1
                assert sub(nn0, nn1, p) == mul(grid, jpoly, p)
                assert [ev(nn0, y, p) for y in ys] == [0] * m
                assert [ev(nn1, y, p) for y in ys] == [0] * m
                assert trim(r0[1::2]) == trim(r1[1::2]) == v
                hits0 = sum(ev(r0, x, p) == 0 for x in full_domain)
                hits1 = sum(ev(r1, x, p) == 0 for x in full_domain)
                assert hits0 == hits1 == m + b
                assert sum(ev(v, y, p) == 0 for y in ys) == b
                checked += 1
                print(
                    json.dumps(
                        dict(
                            test="actual_prime_alias",
                            field=label,
                            n=n,
                            rate=f"1/{rate}",
                            doubled_fibers=b,
                            hits=hits0,
                            full_norm_difference_degree=m + b,
                        )
                    )
                )
    return checked


def production_certificate():
    n = 1 << 30
    m = n // 2
    # Named/lower-rate ceilings from full-prize-review.md; the newer BLS half-rate
    # ceiling is from pole-palette.md. These numbers are context,
    # not outputs of this theorem. The predecessor needs n-ceiling+1 agreements.
    ceilings = {
        "P1": (494925579, 763363329, 918552552, 989855731),
        "P2": (494927053, 771741023, 918552569, 989855740),
        "BLS": (524287870, 794820609, 931135489, 1002438657),
    }
    for field, p in [("P1", P1), ("P2", P2), ("BLS", BLS)]:
        assert (p - 1) % n == 0 and p % 2 == 1
        for rate, ceiling in zip((2, 4, 8, 16), ceilings[field]):
            k, d = n // rate, n // (2 * rate)
            dim = min(2 * d if rate == 2 else 4 * d, m)
            assert dim == (m if rate <= 4 else 2 * k)
            if rate >= 4:
                assert 6 * d - 1 < n and 4 * d <= m
            target_agreements = n - ceiling + 1
            b = max(0, target_agreements - m)
            assert 0 <= b <= d - 2
            assert m + b >= target_agreements
            assert m - d + 1 + b < m
            print(
                json.dumps(
                    dict(
                        test="production_symbolic",
                        field=field,
                        budget=p // (1 << 128),
                        rate=f"1/{rate}",
                        n=n,
                        quotient_length=m,
                        message_dimension=k,
                        norm_envelope_dimension=dim,
                        listed_ceiling=ceiling,
                        predecessor_agreements=target_agreements,
                        alias_hits=m + b,
                        alias_doubled_fibers=b,
                    )
                )
            )


def main():
    rows = rank_controls()
    messages = exhaustive_state_controls()
    aliases = norm_alias_controls()
    production_certificate()
    print(
        json.dumps(
            dict(
                status="PASS",
                sparse_rows=rows,
                exhaustive_messages=messages,
                actual_prime_aliases=aliases,
                claim="norm-envelope obstruction; no list or MCA cutoff established",
            )
        )
    )


if __name__ == "__main__":
    main()
