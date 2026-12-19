#!/usr/bin/env python3
"""Verify the finite ListFold examples and two interactive RS chains.

All probability comparisons use integers and rational numbers. With --recount
the original third-order and the new higher-order interpolation sums are rerun.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import ceil, factorial, prod

from probe_deep_flat_moments import N, P_BLS as q, ROWS, block_counts, multiply
from probe_deep_weighted_stages import PROFILES, extension_reply
from replay_flag_lower_rates import rank_closed, triples

EPS = Q(1, 2**128)
ETA = Q(1, 2**138)
DEGREES = {2: [8, 12, 16, 22, 24, 32, 44, 64], 3: [6, 12]}


def lists2(p, xs, word, hits):
    """Exhaustive RS dimension-two list by two-hit interpolation."""
    assert hits >= 2 and len(set(xs)) == len(xs) == len(word)
    out = {}
    for i, j in combinations(range(len(xs)), 2):
        b = (word[i] - word[j]) * pow(xs[i] - xs[j], -1, p) % p
        a = (word[i] - xs[i] * b) % p
        S = [k for k, x in enumerate(xs) if (a + b * x - word[k]) % p == 0]
        if len(S) >= hits:
            out[a, b] = S
    return out


def rank(p, rows):
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if v[j] % p == 0:
                continue
            if j not in basis:
                basis[j] = [x * pow(v[j], -1, p) % p for x in v]
                break
            v = [(x - v[j] * y) % p for x, y in zip(v, basis[j])]
    return len(basis)


def finite_controls():
    # Three nonempty filtered lists can have empty intersection.
    xs = list(range(5))
    candidates = lists2(7, xs, [0, 0, 0, 3, 4], 3)
    assert set(candidates) == {(0, 0), (0, 1)}
    split = 0
    for points in product(range(7), repeat=3):
        answers = product(*(set((0, x)) for x in points))
        images = {tuple((a + b * x) % 7 for x in points) for a, b in candidates}
        split += any(ans not in images for ans in answers)
    assert split == 7**3 - 1 - 3 * 6

    # Exactly five unfiltered bad labels. At most two survive one shared triple.
    p, m = 131, 5
    edges = list(combinations(range(m), 2))
    assert (m - 1) ** 2 > len(edges) and p > len(edges)
    u = [-i * j % p for i, j in edges]
    v = [i + j for i, j in edges]
    rows = [(1, a, b) for a, b in zip(u, v)]
    xs = []
    for row in rows:
        def extends(x):
            for size in range(1, min(3, len(xs)) + 1):
                for S in combinations(range(len(xs)), size):
                    old = [rows[i] for i in S]
                    if rank(p, old + [row]) > size:
                        continue
                    aug = [rows[i] + (xs[i],) for i in S]
                    if rank(p, aug + [row + (x,)]) == rank(p, old + [row]):
                        return False
            return x not in xs

        xs.append(next(x for x in range(p) if extends(x)))
    for S in combinations(range(len(xs)), 4):
        assert rank(p, [rows[i] + (xs[i],) for i in S]) > rank(p, [rows[i] for i in S])
    bad = {}
    for z in range(p):
        near = lists2(p, xs, [(a + b * z) % p for a, b in zip(u, v)], m - 1)
        if z >= m:
            assert not near
            continue
        assert list(near) == [(z * z, 0)]
        S = near[z * z, 0]
        assert S == [i for i, e in enumerate(edges) if z in e]
        assert not lists2(p, [xs[i] for i in S], [v[i] for i in S], len(S))
        bad[z] = z * z
    # The constant candidates do not depend on the sampled points. Repeating
    # the best single affine response attains the same maximum for any tuple.
    assert max(
        sum((a + z * b - c) % p == 0 for z, c in bad.items())
        for a, b in product(range(p), repeat=2)
    ) == 2
    print(f"Split filters {split}/343. Common responses 2/{p}, ordinary 5/{p}. Grid {xs}")


def modulus(s):
    c = 7 if s in (6, 12, 24) else 5
    assert (q - 1) % s == 0
    root = pow(c, (q - 1) // s, q)
    assert next(i for i in range(1, s + 1) if pow(root, i, q) == 1) == s
    return c


def apply_weight(x, z, mask, b):
    """Projected extension equality kernel at a point x in the base field."""
    s = len(z)
    c = modulus(s)
    w = (1,) + (0,) * (s - 1)
    for u in x:
        t = tuple(((2 * u - 1) * a) % q for a in z)
        t = ((t[0] + 1 - u) % q,) + t[1:]
        w = multiply(w, t, q, 0, c)
        z = multiply(z, z, q, 0, c)
    out = []
    for _ in range(b):
        out.append(sum(a * u for a, u in zip((1,) + mask, w)) % q)
        w = (c * w[-1] % q,) + w[:-1]
    return tuple(out)


def eval_ml(f, x):
    """Coefficient order has the first variable in the low bit."""
    assert len(f) == 2 ** len(x)
    for u in x:
        f = [(a + u * b) % q for a, b in zip(f[::2], f[1::2])]
    return f[0]


def checks():
    assert (q - 1) % N == 0 and pow(5, (q - 1) // 2, q) == q - 1
    # A binary RS fold under the recursive ordering of the exponents.
    root = pow(5, (q - 1) // 16, q)
    zeta = 121
    f = tuple(13 * i + i**3 + 5 for i in range(8))
    g = tuple((a + zeta * b) % q for a, b in zip(f[:4], f[4:]))
    for j in range(8):
        x = pow(root, j, q)
        y = x * x % q
        variables = (y * y % q, y)
        left = eval_ml(f, variables + (x,))
        right = eval_ml(f, variables + (-x,))
        predicted = left + (right - left) * (zeta - x) * pow(-2 * x, -1, q)
        assert predicted % q == eval_ml(g, variables)
    for b, degrees in DEGREES.items():
        for s in degrees:
            z = tuple(pow(13, i, q) for i in range(s))
            mask = tuple(range(1, s))
            out = [0] * b
            for x in product(range(2), repeat=3):
                weight = apply_weight(x, z, mask, b)
                for i in range(b):
                    out[i] += weight[i] * eval_ml(f, x)
            values = tuple(y % q for y in out)
            if s in (6, 8, 12, 22, 44, 64):
                assert values == extension_reply(f, z, mask, b)
            else:
                c = modulus(s)
                power = (1,) + (0,) * (s - 1)
                h = [0] * s
                for a in f:
                    h = [(x + a * y) % q for x, y in zip(h, power)]
                    power = multiply(power, z, q, 0, c)
                assert values[0] == sum(x * a for x, a in zip(h, (1,) + mask)) % q
                h = (c * h[-1],) + tuple(h[:-1])
                assert values[1] == sum(x * a for x, a in zip(h, (1,) + mask)) % q
            # Restriction to a base-field suffix commutes with projection.
            x = (9, 7)
            lo = apply_weight(x + (0,), z, mask, b)
            hi = apply_weight(x + (1,), z, mask, b)
            assert apply_weight(x + (zeta,), z, mask, b) == tuple(
                (a + zeta * (u - a)) % q for a, u in zip(lo, hi)
            )
    # Both aggregate equations impose independent conditions.
    # Toeplitz batching gamma[0:b], gamma[1:b+1] uses b+1 samples.
    for b in DEGREES:
        for e in product(range(5), repeat=b):
            if any(e):
                assert rank(5, [e + (0,), (0,) + e]) == 2


def original_bounds(r, step):
    n = N // step
    k = n // r["den"]
    A = n - (r["floor"] - 1) // step
    m, W, V = r["m"], r["W"], r["V"]
    assert 3 < k <= A and m * A > (k - 1) * V
    assert m * A * r["Z"] > (k - 1) * r["T"] + n * r["rank"]
    B = Q(n * k, A)
    choices = []
    for b in range(1, 8):
        J = V + b * W
        M = prod(1 + b * i for i in range(4))
        C = b + 2 * (J - 1 - 3 * b)
        assert C >= b >= 1 and 1 + 3 * b < k
        if M <= B * C:
            choices.append(J * (B * C) ** 3 / M)
    X = 2 * (W // 3) * V
    Y = 2 * X**2
    assert 0 < W // 3 and max(2 * Y**2, k) < q
    price = min(choices) + X * (2 * B * (X - 1))**2 + 2 * Y * B * (Y - 1) + 2 * Y**2
    return n, k, ceil(price)


def original(r, recount):
    if recount:
        m, W, V = r["m"], r["W"], r["V"]
        assert rank_closed(m, W, W, V) == r["rank"] and V >= W
        Z = T = 0
        for i, j, a in triples(W):
            h = i + j + a
            Z += V - h + 1
            T += (V + h) * (V - h + 1) // 2
        assert (Z, T) == (r["Z"], r["T"])
    step = 1
    _, k, L = original_bounds(r, step)
    total, draws = Q(0), 0
    while k > 32:
        step *= 2
        n, k, Ld = original_bounds(r, step)
        a = k.bit_length() - 1
        rho = 1 - Q(q - 1, q)**a
        total += (L * (L - 1) // 2) * rho**3 + Ld * rho + Q(n + Ld + 2, q)
        L = Ld
        draws += 3 * a
    assert k == 32 and total < EPS
    return report(r["den"], r["floor"] - 1, "points", total, draws)


@cache
def scaled(profile, step):
    """Use the direct-stage bound even on small layers. Try weighted stages too."""
    r, m, den, W, V, e, R, Z, T = profile
    n = N // step
    k = n // den
    A = n - e // step
    assert r < k <= A <= n < q and max(V, W, 1 + 7 * r) < q
    assert m * A > (k - 1) * V and m * A * Z > n * R + (k - 1) * T
    incidence = prod(Q(n - k + i, A - k + i) for i in range(1, r + 1))
    direct = incidence * sum(i * (1 + 2 * k * (i - 1))**r for i in range(1, V + 1))
    L = ceil(direct)
    B = Q(k * n, A)
    if B >= factorial(r):
        costs = []
        for x in range(min(V, W // r)):
            options = []
            for b in range(1, 8):
                M = prod(1 + b * i for i in range(r + 1))
                J = V - x + b * (W - r * x)
                C = b + 2 * (J - 1 - b * r)
                assert J >= 1 + b * r and C >= b >= 1
                if M <= B * C:
                    options.append(J * (B * C)**r / M)
            if not options:
                break
            costs.append(min(options))
        else:
            J = V + W
            lower = V * J * (2 * B * J)**(r - 1) / factorial(r)
            L = min(L, ceil(sum(costs) + lower))
    return n, k, A, L


def select_map(n, k, A, L, b):
    """Minimize the extension degree within the fixed menu for a per-fold target."""
    for s in DEGREES[b]:
        options = []
        for j in range(1, s // b + 1):
            assert j <= k
            D = n * Q(n - k + 1, A - k + 1)**(j - 1)
            p = Q(1, q**(b * j)) + Q(k - 1, q**s)
            m = j + 2
            value = L**m * p / ETA
            if value >= 1:
                continue
            d = (value.denominator.bit_length() - value.numerator.bit_length() + 1) // m
            if value * 2**(d * m) > 1:
                d -= 1
            assert value * 2**(d * m) <= 1 < value * 2**((d + 1) * m)
            options.append((D / q + Q(1, 2**d), j))
        if options:
            fee, j = min(options)
            if fee <= Q(1, 2**(133 + b)):
                return s, j, fee
    raise AssertionError("No projected map in the menu meets the local target")


def projected(profile, b, show):
    den, e = profile[2], profile[5]
    step = 1
    nu, ku, Au, Lu = scaled(profile, step)
    draws, total, schedule = 0, Q(0), []
    while ku > 32:
        step *= 2
        n, k, A, L = scaled(profile, step)
        assert nu == 2 * n and ku == 2 * k
        s, j, fold = select_map(n, k, A, L, b)
        draws += 2 * s - 1
        schedule.append(f"{s}/{j}")
        bucket = Q(nu - ku + 1, Au - ku + 1)**2 + 2**70
        p2 = Q(1, q**(2 * b)) + Q(k - 1, q**s)
        assert 2 * b <= s and Lu**3 * p2 <= ETA * 2**210
        total += 2 * ETA + fold + Q(L, q**2) + 2 * bucket / q
        nu, ku, Au, Lu = n, k, A, L
    assert ku == 32 and total < Q(1, 2**132)
    if show:
        print(" s/j =", ", ".join(schedule))
    return report(den, e, str(b), total, draws)


def report(den, e, variant, total, draws):
    agreement = Q(N - e, N)
    t = next(i for i in range(1, 400) if total + agreement**i <= EPS)
    assert total + agreement**(t - 1) > EPS
    if variant != "points":
        assert agreement**(t - 1) > EPS
    bits = max(i for i in range(256) if total * 2**i <= 1)
    print(f"1/{den} | {variant} | {e:,} | {bits} | {draws} | {t}")
    return t


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--recount", action="store_true", help="Recompute Taylor sums.")
    parser.add_argument("--schedule", action="store_true", help="Print the per-fold degrees and ranks.")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    finite_controls()
    checks()
    print("rate | checks | errors | algebraic bits | pre-response field draws | queries")
    for row, profile, t0, t1 in zip(
        ROWS, PROFILES[-4:], (229, 111, 74, 55), (215, 104, 69, 52), strict=True
    ):
        assert row["den"] == profile[2] and 0 < row["floor"] - 1 < profile[5]
        assert original(row, args.recount) == t0
        if args.recount:
            r, m, _, W, V = profile[:5]
            assert block_counts(r, m, W, V) == profile[6:]
        for outputs in (2, 3):
            assert projected(profile, outputs, args.schedule) == t1
