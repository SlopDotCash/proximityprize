#!/usr/bin/env python3
"""Power-sum challenges for interactive ListFold. See deep-power-sums.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, lcm, prod

from probe_deep_flat_moments import check_moduli, multiply
from probe_deep_listfold import DEGREES, EPS, N, PROFILES, eval_ml, modulus, q, scaled

# X^b - linear*X - constant. The quintic is checked by Frobenius.
MOD = {2: (0, 5), 3: (0, 7), 4: (0, 5), 5: (1, 2), 6: (0, 7)}
ZERO = (0, 0)


def add(x, y, p):
    return tuple((a + b) % p for a, b in zip(x, y, strict=True))


def power_sum(coefficients, points, p=q, mod=None):
    """Base coefficients in increasing powers. Return b base coordinates."""
    if not points or len(points[0]) < 2 or not coefficients:
        raise ValueError("empty or invalid challenge")
    b = len(points[0])
    if not all(len(x) == b for x in points):
        raise ValueError("inconsistent extension")
    params = MOD[b] if mod is None else mod
    out = (0,) * b
    # The first point has exponent one. Reverse the ordering of the
    # variables when proving the diagonal leading term bound.
    for i, x in enumerate(points, 1):
        v = (0,) * b
        for a in reversed(coefficients):
            v = multiply(v, x, p, *params)
            v = ((v[0] + a) % p,) + v[1:]
        for _ in range(i):
            v = multiply(v, x, p, *params)
        out = add(out, v, p)
    return out


def weight(x, points):
    """The b multilinear weights at a Boolean or base-field point."""
    b = len(points[0])
    out = (0,) * b
    for i, z in enumerate(points, 1):
        v = (1,) + (0,) * (b - 1)
        for _ in range(i):
            v = multiply(v, z, q, *MOD[b])
        for u in x:
            t = tuple(((2 * u - 1) * a) % q for a in z)
            t = ((t[0] + 1 - u) % q,) + t[1:]
            v = multiply(v, t, q, *MOD[b])
            z = multiply(z, z, q, *MOD[b])
        out = add(out, v, q)
    return out


def batch(errors, gamma, p=q, nonsquare=5):
    """Two equation increments from one uniform quadratic-extension point."""
    v = ZERO
    for a in reversed(errors):
        v = multiply(((v[0] + a) % p, v[1]), gamma, p, 0, nonsquare)
    return v


def weights(degrees):
    """Exact positive integral monomial weights giving distinct pure leaders."""
    j = len(degrees)
    assert j >= 1 and 0 <= degrees[0]
    w = [Q(1)]
    for i, (a, b) in enumerate(zip(degrees, degrees[1:])):
        assert a < b
        lo, hi = Q(b + j - i, b + j - i - 1), Q(a + j - i, a + j - i - 1)
        w.append(w[-1] * (lo + hi) / 2)
    scale = lcm(*(x.denominator for x in w))
    w = [int(x * scale) for x in w]
    for i, d in enumerate(degrees):
        scores = [(d + j - t) * v for t, v in enumerate(w)]
        assert [s for s, v in enumerate(scores) if v == max(scores)] == [i]
    return w


def echelon(p, k, degrees):
    """Enumerate reduced bases by decreasing leading degree within each row."""
    free = [(i, t) for i, d in enumerate(degrees) for t in range(d) if t not in degrees]
    for coefficients in product(range(p), repeat=len(free)):
        rows = [[int(t == d) for t in range(k)] for d in degrees]
        for (i, t), c in zip(free, coefficients):
            rows[i][t] = c
        yield rows


def controls():
    # All nonzero subspaces and all response fibres over F_3, with three
    # coefficients and points in F_9 = F_3[X]/(X^2+1).
    small = list(product(range(3), repeat=2))
    cases = total = 0
    for j in (1, 2, 3):
        for degrees in combinations(range(3), j):
            weights(degrees)
            bound = prod(d + j - i for i, d in enumerate(degrees))
            assert 1 <= bound <= 3**j
            for rows in echelon(3, 3, degrees):
                counts = Counter(
                    tuple(power_sum(f, pts, 3, (0, 2)) for f in rows)
                    for pts in product(small, repeat=j)
                )
                assert max(counts.values()) <= bound
                cases += 1
                total += sum(counts.values())
    assert cases == 27 and total == 1899
    batches = 0
    for b in MOD:
        for e in product(range(3), repeat=b):
            if any(e):
                counts = Counter(batch(e, z, 3, 2) for z in small)
                assert max(counts.values()) <= b
                batches += 1
    assert batches == 1084
    print("subspaces", cases, "point tuples", total, "nonzero batches", batches)
    # Each of the ten triples of sites uniquely interpolates X^3 over F_5.
    # No quadratic agrees on four sites. The shortened cap is attained.
    count = sum(
        sum((a + b*x + c*x*x - x**3) % 5 == 0 for x in range(5)) >= 3
        for a, b, c in product(range(5), repeat=3)
    )
    assert shorten((5, 3, 3, 125))[-1] == count == 10
    check_moduli()
    for b, (linear, c) in MOD.items():
        if b != 5:
            assert not linear and (q - 1) % b == 0
            y = pow(c, (q - 1) // b, q)
            assert next(i for i in range(1, b + 1) if pow(y, i, q) == 1) == b
        points = [tuple((i * 33 + 17 * r)**7 % q for i in range(b)) for r in range(1, 5)]
        f = tuple(9 + 7 * i**3 for i in range(8))
        for j in (1, 2, 4):
            value = (0,) * b
            for x in product(range(2), repeat=3):
                part = tuple(t * eval_ml(f, x) for t in weight(x, points[:j]))
                value = add(value, part, q)
            assert value == power_sum(f, points[:j])
    for s in DEGREES[2]:
        modulus(s)
    print("Boolean weights and extension checks passed")


BITS = 184
SCALE = 2**BITS
LIMIT = SCALE >> 128


def scaled_root(val, m):
    """Ceiling of 2^BITS times a positive root, by integer bisection."""
    assert val > 0
    a, b = val.numerator << (BITS*m), val.denominator
    if a > b * LIMIT**m:
        return LIMIT + 1
    target = (a - 1) // b
    lo, hi = 0, 1 << ((target.bit_length() + m - 1) // m)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**m <= target:
            lo = mid
        else:
            hi = mid
    assert (hi - 1)**m * b < a <= hi**m * b
    return hi


def shorten(row):
    """Double-count common s-subsets, then use residual hit incidence."""
    n, k, A, L = row
    d = k - 1
    assert A > d and A < n
    den = n + d - 2 * A
    start = max(0, (n*d - A*A) // den + 1) if den > 0 else 0
    for s in range(start, min(k, 1024)):
        margin = (A - s)**2 - (n - s) * (d - s)
        if margin > 0:
            per_subset = (n - s) * (A - d) // margin
            L = min(L, comb(n, s) * per_subset // comb(A, s))
    assert L > 0
    return n, k, A, L


def costs(lower, upper, b, j, pj, p2):
    n, k, A, L = lower
    nu, ku, Au, Lu = upper
    D = n * Q(n - k + 1, A - k + 1)**(j - 1)
    C = Q(nu - ku + 1, Au - ku + 1)**2
    folding = scaled_root(L**(j + 2) * pj, j + 2)
    if folding > LIMIT:
        return LIMIT + 1
    # Divide by q before rounding the upper-list cube root.
    lift = scaled_root((Q(2 * Lu, q))**3 * p2, 3)
    return folding + lift + ceil(SCALE * ((D + 2*C) / q + Q(b * L, q**2)))


def options(lower, upper, b):
    n, k, A, L = lower
    p = Q(k, q**b)
    best = LIMIT
    for j in range(1, min(k, 80) + 1):
        # The flat term alone already dominates every cheaper option.
        if n * (n - k + 1)**(j - 1) * SCALE >= best * q * (A - k + 1)**(j - 1):
            break
        if L**(j + 2) * k**j * 2**(128*(j + 2)) > q**(b*j):
            continue
        cost = costs(lower, upper, b, j, p**j, p**min(j, 2))
        if cost < best:
            best = cost
            yield b*j, b, "P", j, cost
        if best <= 1:
            break
    if b == 2:
        for s in DEGREES[b]:
            p2 = Q(1, q**(2 * b)) + Q(k - 1, q**s)
            vals = []
            for j in range(1, min(s // b, k) + 1):
                pj = Q(1, q**(b * j)) + Q(k - 1, q**s)
                vals.append((costs(lower, upper, b, j, pj, p2), j))
            cost, j = min(vals)
            if cost < LIMIT:
                yield 2*s - 1, b, "N", j, cost


def best_plan(layers, mode, budget):
    """Keep the cheapest error bill at each seed length after every fold."""
    plans = {0: (0, [])}
    for layer in layers:
        choices = []
        best = budget + 1
        for row in sorted(layer, key=lambda x: (x[0], x[-1], x[1])):
            if (mode == "mix" or row[1] == mode) and row[-1] < best:
                best = row[-1]
                choices.append(row)
        nxt = {}
        for draws, (cost, plan) in plans.items():
            for row in choices:
                size, bill = draws + row[0], cost + row[-1]
                if bill <= budget and (size not in nxt or bill < nxt[size][0]):
                    nxt[size] = (bill, plan + [row])
        plans = {}
        best = budget + 1
        for size in sorted(nxt):
            if nxt[size][0] < best:
                plans[size] = nxt[size]
                best = nxt[size][0]
    assert plans
    return plans[min(plans)][1]


def chain(profile, show):
    den, e = profile[2], profile[5]
    u = shorten(scaled(profile, 1))
    layers = []
    improved = 0
    while u[1] > 32:
        row = scaled(profile, 2**(len(layers) + 1))
        v = shorten(row)
        improved += v[-1] < row[-1]
        assert v[0] * 2 == u[0] and v[1] * 2 == u[1]
        layers.append([x for b in MOD for x in options(v, u, b)])
        u = v
    assert u[1] == 32
    agreement = Q(N - e, N)
    t = next(i for i in range(1, 400) if agreement**i <= EPS)
    budget = LIMIT - ceil(SCALE * agreement**t)
    result = []
    print("shortened caps", improved, "of", len(layers))
    for mode in (*MOD, "mix"):
        plan = best_plan(layers, mode, budget)
        total = Q(sum(x[-1] for x in plan), SCALE)
        draws = sum(x[0] for x in plan)
        replies = sum(x[1] for x in plan)
        normal = sum(x[2] == "N" for x in plan)
        assert total + agreement**t <= EPS < agreement**(t - 1)
        bits = max(i for i in range(256) if total * 2**i <= 1)
        print(f"1/{den} | {mode} | {normal} | {draws} | {draws + 3*len(plan)} | {replies} | {bits} | {t}")
        if show:
            print(" schedule", " ".join(f"{m}{d}/{b}/{j}" for d, b, m, j, _ in plan))
        result.append((draws, replies, t))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--schedule", action="store_true", help="show method, draws, b and rank per fold")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    controls()
    print("rate | replies per row | normalized layers | seed draws | all field draws | sum b | bits | queries")
    for profile, expected in zip(PROFILES[-4:], [
        (507, 177, 172, 150, 144, 116),
        (505, 177, 168, 145, 138, 114),
        (569, 174, 160, 140, 132, 110),
        (532, 171, 152, 135, 126, 106),
    ], strict=True):
        result = chain(profile, args.schedule)
        assert tuple(row[0] for row in result) == expected
