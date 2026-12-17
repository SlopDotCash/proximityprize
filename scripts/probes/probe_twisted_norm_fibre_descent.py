#!/usr/bin/env python3
"""Exact tests for TwistedNormFibreDescent; no floating point or external packages.

The arbitrary-receiver theorem and octagon algebra are proved in Lean. Finite
censuses below are independent tests, not extrapolated production proofs.
"""

from collections import Counter
from itertools import product
import json
import random

PRIMES = {
    "P1": 365375409332725729550921208179070755120141565953,
    "P2": 730750818665451459101842416358141509841924915201,
    "BLS": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}


def emit(**kw):
    print(json.dumps(kw, sort_keys=True), flush=True)


def root(p, n):
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("no root")


def ev(f, x, p):
    out = 0
    for c in reversed(f):
        out = (out * x + c) % p
    return out


def mul(f, g, p):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % p
    return tuple(out)


def state(values, receiver, step, p):
    n = len(values)
    r = [(u - v) % p for u, v in zip(receiver, values)]
    return tuple(r[j] * r[(j + step) % n] % p for j in range(n))


def solve(rows, n, p):
    """Exact forward elimination, followed by a directly checked solution."""
    original = [list(r) for r in rows]
    piv = {}
    for row in rows:
        row = [x % p for x in row]
        for j, basis in sorted(piv.items()):
            if row[j]:
                c = row[j]
                row = [(a - c * b) % p for a, b in zip(row, basis)]
        j = next((j for j in range(n) if row[j]), None)
        if j is None:
            if row[n]:
                return None
        else:
            c = pow(row[j], -1, p)
            piv[j] = [c * a % p for a in row]
    answer = [0] * n
    for j, row in sorted(piv.items(), reverse=True):
        answer[j] = (row[n] - sum(row[t] * answer[t] for t in range(j + 1, n))) % p
    assert all((sum(a * b for a, b in zip(r[:n], answer)) - r[n]) % p == 0 for r in original)
    return answer


def local_identity_tests():
    rng = random.Random(2804)
    count = 0
    for p in (2, 3, 17, *PRIMES.values()):
        for _ in range(200):
            u, v, w, a, b, c, d, e, f = [rng.randrange(p) for _ in range(9)]
            eq1, eq2 = u * b + v * a - a * b, u * e + v * d - d * e
            eq3, eq4 = v * c + w * b - b * c, v * f + w * e - e * f
            delta, delta1 = b * d - e * a, c * e - f * b
            lhs = b * e * (b - e) * (c * d - f * a)
            rhs = -(e * eq3 - b * eq4) * delta - (e * eq1 - b * eq2) * delta1
            assert (lhs - rhs) % p == 0
            count += 1
    emit(test="local_identity", exact_checks=count)


def exhaustive_receivers():
    """Every triple of degree<=1 messages over F17, every receiver on mu8.

    Subtract the first message and scale by the leading coefficient of the
    first nonzero difference. It suffices to take that difference monic.
    Consistency of the receiver equations is decided by exact row reduction.
    """
    p, n, D = 17, 8, 1
    z = root(p, n)
    xs = [pow(z, j, p) for j in range(n)]
    hs = [(1, 0)] + [(a, 1) for a in range(p)]
    gs = list(product(range(p), repeat=2))
    checks = 0
    for h in hs:
        hv = [ev(h, x, p) for x in xs]
        for g in gs:
            if g == (0, 0) or g == h:
                continue
            gv = [ev(g, x, p) for x in xs]
            rows = []
            for vals in (hv, gv):
                for j in range(n):
                    row = [0] * (n + 1)
                    row[j] = vals[(j + 1) % n]
                    row[(j + 1) % n] = vals[j]
                    row[n] = vals[j] * vals[(j + 1) % n] % p
                    rows.append(row)
            assert solve(rows, n, p) is None
            checks += 1
    assert 5 * D < n
    emit(
        test="all_receivers_all_triples",
        p=p,
        n=n,
        degree=D,
        normalized_systems=checks,
        consistent_systems=0,
    )


def finite_fibre_censuses():
    rng = random.Random(2816)
    total = 0
    for p, n, D in ((17, 8, 1), (17, 16, 2), (97, 16, 1)):
        assert 5 * D < n and n // 2 > D
        z = root(p, n)
        xs = [pow(z, j, p) for j in range(n)]
        centers = [[j % 2 for j in range(n)], [0] * n]
        centers += [[rng.randrange(p) for _ in range(n)] for _ in range(3)]
        maxima = []
        for u in centers:
            counts = Counter()
            for f in product(range(p), repeat=D + 1):
                vals = [ev(f, x, p) for x in xs]
                counts[state(vals, u, 1, p)] += 1
            maximum = max(counts.values())
            assert maximum <= 2
            maxima.append(maximum)
            total += p ** (D + 1)
        assert maxima[0] == 2
        emit(
            test="complete_message_censuses",
            p=p,
            n=n,
            degree=D,
            receivers=len(centers),
            maximum_fibres=maxima,
        )
    emit(test="census_total", messages=total)


def octagon(p, z):
    i = z * z % p
    a = mul((-i % p, 1), (1, 0, 1), p)
    b = mul(mul((-i % p, 1), (-z % p, 1), p), (pow(z, 3, p), 1), p)
    b = tuple(c * pow(2, -1, p) % p for c in b)
    assert a != b and len(a) == len(b) == 4 and a[-1] and b[-1]
    xs = [pow(z, j, p) for j in range(8)]
    u = [ev(a, x, p) if j in (0, 3, 5) else 0 for j, x in enumerate(xs)]
    words = [[0] * 8, [ev(a, x, p) for x in xs], [ev(b, x, p) for x in xs]]
    expected = ({1, 2, 4, 6, 7}, {0, 2, 3, 5, 6}, {1, 2, 3, 5, 7})
    for vals, hits in zip(words, expected):
        assert {j for j in range(8) if vals[j] == u[j]} == hits
        assert state(vals, u, 1, p) == (0,) * 8
    return a, b, u


def actual_prime_lifts():
    n, m = 2**30, 2**27
    cases = 0
    for label, p in PRIMES.items():
        generator = root(p, n)
        z = pow(generator, m, p)
        a, b, u = octagon(p, z)
        # Sparse production messages have exponents 0,m,2m,3m. Compare
        # this representation with evaluation through the quotient map.
        indices = list(range(32)) + [n // 2 - 1, n // 2, n - 1]
        indices += [random.Random(2800 + j).randrange(n) for j in range(32)]
        for j in indices:
            x = pow(generator, j, p)
            y = pow(x, m, p)
            assert y == pow(z, j % 8, p)
            for f in ((0,), a, b):
                direct = sum(c * pow(x, m * d, p) for d, c in enumerate(f)) % p
                assert direct == ev(f, y, p)
                nex = pow(generator, (j + 1) % n, p)
                direct_next = sum(c * pow(nex, m * d, p) for d, c in enumerate(f)) % p
                assert (u[j % 8] - direct) * (u[(j + 1) % 8] - direct_next) % p == 0
                cases += 1
        t = {"P1": 578816246, "P2": 578814772, "BLS": 549453955}[label]
        assert 3 * m < n // 2 and 5 * m >= t
        emit(
            test="half_rate_production_collision",
            field=label,
            n=n,
            message_degree=3 * m,
            common_state="zero",
            messages=3,
            agreements_each=5 * m,
            predecessor_agreements=t,
            agreement_surplus=5 * m - t,
            scope="written uniform lift; exact base and sparse evaluations",
        )
    # Check additional small fields as controls, not a characteristic transfer.
    for p in (17, 41, 73, 97, 193, 257, 65537):
        octagon(p, root(p, 8))
    emit(test="production_sparse_evaluations", checks=cases)


def independent_controls():
    # Enumerate all receivers and all linear messages, then compare their
    # three-collision verdict to solving the normalized receiver equations.
    p, n = 5, 4
    z = root(p, n)
    xs = [pow(z, j, p) for j in range(n)]
    messages = list(product(range(p), repeat=2))
    values = [[ev(f, x, p) for x in xs] for f in messages]
    maximum = 0
    for u in product(range(p), repeat=n):
        counts = Counter()
        for vals in values:
            # Deliberately independent of state(): literal four products.
            a, b, c, d = [(x - y) % p for x, y in zip(u, vals)]
            counts[(a * b % p, b * c % p, c * d % p, d * a % p)] += 1
        maximum = max(maximum, max(counts.values()))
    assert maximum == 2
    systems = 0
    for h in [(1, 0)] + [(a, 1) for a in range(p)]:
        for g in messages:
            if g == h or g == (0, 0):
                continue
            rows = []
            for f in (h, g):
                vals = [ev(f, x, p) for x in xs]
                for j in range(n):
                    r = [0] * (n + 1)
                    r[j], r[(j + 1) % n] = vals[(j + 1) % n], vals[j]
                    r[n] = vals[j] * vals[(j + 1) % n] % p
                    rows.append(r)
            assert solve(rows, n, p) is None
            systems += 1
    # Positive controls rule out a solver that always declares inconsistency.
    for p in (17, *PRIMES.values()):
        z = root(p, 8)
        a, b, _ = octagon(p, z)
        rows = []
        for f in (a, b):
            vals = [ev(f, pow(z, j, p), p) for j in range(8)]
            for j in range(8):
                r = [0] * 9
                r[j], r[(j + 1) % 8] = vals[(j + 1) % 8], vals[j]
                r[8] = vals[j] * vals[(j + 1) % 8] % p
                rows.append(r)
        solution = solve(rows, 8, p)
        assert solution is not None
        states = {
            state([ev(f, pow(z, j, p), p) for j in range(8)], solution, 1, p) for f in ((0,), a, b)
        }
        assert len(states) == 1
    for p in PRIMES.values():
        z = root(p, 16)
        f = (1, 1)
        left = ev(f, 1, p) * ev(f, z, p) % p
        right = ev(f, -1, p) * ev(f, -z, p) % p
        assert left != right and (left - right - 2 * (1 + z)) % p == 0
    emit(
        test="independent_controls",
        brute_force_receivers=625,
        brute_force_messages_each=25,
        normalized_systems=systems,
        positive_solver_controls=4,
        square_quotient_failures=3,
    )


def missing_order_counterexample():
    for label, p in {"small": 17, **PRIMES}.items():
        z = root(p, 16)
        xs = [pow(z, j, p) for j in range(16)]
        words = set()
        for a, b, sign in product((1, -1), repeat=3):
            f = mul((-a % p, 1), (-b * z % p, 1), p)
            words.add(tuple(sign * c % p for c in f))
        assert len(words) == 8
        norms = {state([ev(f, x, p) for x in xs], [0] * 16, 8, p) for f in words}
        assert len(norms) == 1 and 5 * 2 < 16
        emit(
            test="order_guard_necessary",
            field=label,
            rotation=-1,
            n=16,
            degree=2,
            common_state_messages=8,
        )


def production_windows():
    n = 2**30
    for r in (2, 4, 8, 16):
        D = n // r - 1
        emit(
            test="four_rate_degree_guard",
            denominator=r,
            degree=D,
            five_degree=5 * D,
            n=n,
            two_message_theorem_applies=5 * D < n,
        )
    # The elementary alternating receiver attains the cap at both lower rates.
    for p in PRIMES.values():
        u = [j % 2 for j in range(16)]
        assert state([0] * 16, u, 1, p) == state([1] * 16, u, 1, p) == (0,) * 16
    emit(test="lower_rate_sharpness", messages=2, agreement_fraction="1/2")


def main():
    local_identity_tests()
    exhaustive_receivers()
    finite_fibre_censuses()
    actual_prime_lifts()
    independent_controls()
    missing_order_counterexample()
    production_windows()
    emit(result="PASS", production_threshold_improved=False)


if __name__ == "__main__":
    main()
