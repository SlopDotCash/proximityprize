#!/usr/bin/env python3
"""Exact cubic-fiber census on mu_64 and reciprocal-minor regressions.

Default: exhaustive censuses over F_65537 and the displayed budget-16
Proth prime. --small-fields adds complete censuses in characteristics
193 and 257. No sampling, floating point, dependencies, or input files.
The census certifies cubic pencils, not arbitrary MCA syndrome lines.
"""

from argparse import ArgumentParser
from itertools import combinations
from math import isqrt

N = 64
BUDGET_PRIME = 65545 * 2**116 + 1


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def proth(k, m, witness):
    p = k * 2**m + 1
    require(k % 2 == 1 and 0 < k < 2**m, "invalid Proth shape")
    require(pow(witness, (p - 1) // 2, p) == p - 1, "invalid Proth witness")
    return p


def representatives(n):
    """Only genuine domain projectivities: rotation and inversion."""
    seen, result = set(), []
    for triple in combinations(range(n), 3):
        if triple in seen:
            continue
        result.append(triple)
        for sign in (1, -1):
            for shift in range(n):
                seen.add(tuple(sorted((sign * x + shift) % n for x in triple)))
    require(len(seen) == n * (n - 1) * (n - 2) // 6, "incomplete orbit cover")
    return result


def evaluate(coeff, x, p):
    value = 1  # monic cubic; coefficients ordered by descending degree
    for c in coeff:
        value = (value * x + c) % p
    return value


def verify_fibers(n, p, roots, triples, coeff, witness, expected):
    """Independent evaluation on every grid site for the winning pencil."""
    index = {t: i for i, t in enumerate(triples)}
    a, b = (coeff[index[t]] for t in witness[:2])
    fibers = {}
    for i, x in enumerate(roots):
        u, v = evaluate(a, x, p), evaluate(b, x, p)
        require(u or v, "common root in defining fibers")
        key = None if v == 0 else u * pow(v, -1, p) % p
        fibers.setdefault(key, []).append(i)
    full = {tuple(xs) for xs in fibers.values() if len(xs) == 3}
    require(all(len(xs) <= 3 for xs in fibers.values()), "degree-three root bound failed")
    require(full == set(witness) and len(full) == expected, "independent fiber count mismatch")
    require(
        len(set().union(*(set(t) for t in full))) == 3 * expected, "full fibers are not disjoint"
    )


def census(n, p, witness_base, expected, use_orbits=True):
    g = pow(witness_base, (p - 1) // n, p)
    require(pow(g, n, p) == 1 and pow(g, n // 2, p) != 1, "wrong grid order")
    roots = [pow(g, i, p) for i in range(n)]
    triples = list(combinations(range(n), 3))
    coeff, masks = [], []
    for a, b, c in triples:
        x, y, z = roots[a], roots[b], roots[c]
        coeff.append((-(x + y + z) % p, (x * y + x * z + y * z) % p, -x * y * z % p))
        masks.append((1 << a) | (1 << b) | (1 << c))
    index = {t: i for i, t in enumerate(triples)}
    reps = representatives(n) if use_orbits else triples
    best, winning, rows_checked = 0, None, 0
    for number, a in enumerate(reps):
        i = index[a]
        ca, mask = coeff[i], masks[i]
        rows, prefix = [], [1]
        for j, cb in enumerate(coeff):
            if mask & masks[j]:
                continue
            delta = tuple((cb[k] - ca[k]) % p for k in range(3))
            lead = next(k for k, value in enumerate(delta) if value)
            rows.append((j, lead, delta))
            prefix.append(prefix[-1] * delta[lead] % p)
        rows_checked += len(rows)
        # One exact inversion for all projective difference vectors at this anchor.
        inverse, groups = pow(prefix[-1], -1, p), {}
        for k in range(len(rows) - 1, -1, -1):
            j, lead, delta = rows[k]
            inv = inverse * prefix[k] % p
            inverse = inverse * delta[lead] % p
            require(inv * delta[lead] % p == 1, "batch inversion mismatch")
            key = (lead,) + tuple(delta[t] * inv % p for t in range(lead + 1, 3))
            groups.setdefault(key, []).append(j)
        require(inverse == 1, "batch inverse did not telescope")
        for js in groups.values():
            if len(js) + 1 > best:
                best = len(js) + 1
                winning = [a] + [triples[j] for j in js]
        if n == N and number % 100 == 0:
            print(f"p={p} anchors={number}/{len(reps)} current_max={best}", flush=True)
    require(best == expected, f"unexpected maximum {best}, expected {expected}")
    verify_fibers(n, p, roots, triples, coeff, winning, expected)
    if n == N and use_orbits:
        require(len(reps) == 341 and rows_checked == 12272590, "census coverage changed")
    print(
        f"EXACT n={n} p={p} generator={g} anchors={len(reps)} "
        f"pairs={rows_checked} maximum={best} fibers={winning}",
        flush=True,
    )
    return best


# Integer arithmetic in Z[z]/(z^32+1).
def zpower(exponent):
    exponent %= 64
    return tuple((1 if exponent < 32 else -1) if j == exponent % 32 else 0 for j in range(32))


ZERO = (0,) * 32


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(a, b):
    out = [0] * 32
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[(i + j) % 32] += x * y * (1 if i + j < 32 else -1)
    return tuple(out)


def conjugate(a):
    out = ZERO
    for i, x in enumerate(a):
        out = add(out, tuple(x * y for y in zpower(-i)))
    return out


def symmetric(triple):
    a = ZERO
    for x in triple:
        a = add(a, zpower(x))
    b = ZERO
    for x, y in combinations(triple, 2):
        b = add(b, zpower(x + y))
    u = zpower(sum(triple))
    require(b == mul(u, conjugate(a)), "self-reciprocity failed")
    return a, b, u


def chord(a, b, c, u, v, w):
    return sub(mul(sub(v, u), sub(c, a)), mul(sub(w, u), sub(b, a)))


def cyclotomic_norm(coeff):
    """Successive exact quadratic norms, with negacyclic multiplication."""

    def product(a, b):
        size = len(a)
        out = [0] * size
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[(i + j) % size] += x * y * (1 if i + j < size else -1)
        return out

    coeff = list(coeff)
    while len(coeff) > 1:
        even, odd = coeff[::2], coeff[1::2]
        aa, bb = product(even, even), product(odd, odd)
        times_y = [-bb[-1]] + bb[:-1]
        coeff = [a - b for a, b in zip(aa, times_y)]
    return coeff[0]


def evaluate_ring(coeff, x, p):
    out = 0
    for a in reversed(coeff):
        out = (out * x + a) % p
    return out


def algebra_regressions():
    # A characteristic-independent lower witness, embedded from mu_16.
    fibers = ((0, 4, 32), (8, 36, 40), (12, 20, 28))
    abc = [symmetric(t) for t in fibers]
    for i, j in combinations(range(3), 2):
        require(
            chord(*(row[i] for row in abc), *(row[j] for row in abc)) == ZERO,
            "integral three-fiber witness failed",
        )
    require(len({t for f in fibers for t in f}) == 9, "lower fibers overlap")
    # Distinct-product reciprocal identity on noncollinear control triples.
    rows = [symmetric(t) for t in ((0, 1, 2), (4, 7, 12), (5, 9, 25))]
    a, b, u = (tuple(row[i] for row in rows) for i in range(3))
    first, second = chord(*a, *u), chord(*b, *u)
    require(first != ZERO, "control unexpectedly collinear")
    require(
        second == sub(ZERO, mul(mul(mul(*u[:2]), u[2]), conjugate(first))),
        "reciprocal-minor identity failed",
    )
    # Equal products, but a genuinely nonzero anti-invariant minor.
    rows = [symmetric(t) for t in ((0, 1, 14), (2, 5, 8), (3, 4, 8))]
    a = tuple(row[0] for row in rows)
    abar = tuple(conjugate(x) for x in a)
    anti = chord(*abar, *a)
    require(anti != ZERO and conjugate(anti) == sub(ZERO, anti), "anti-invariant control failed")
    real = mul(zpower(16), anti)
    require(conjugate(real) == real, "fixed-subfield control failed")
    require(cyclotomic_norm(sub(zpower(0), zpower(1))) == 2, "quadratic norm descent failed")
    real_norm_square = cyclotomic_norm(real)
    real_norm = isqrt(real_norm_square)
    require(
        real_norm**2 == real_norm_square and 0 < real_norm <= 3**56,
        "real-subfield norm control failed",
    )
    # Three actual full fibers in characteristic 193.
    # Their nonzero complex minor vanishes at two inverse primitive roots.
    exceptional = [symmetric(t) for t in ((0, 1, 2), (3, 17, 61), (4, 5, 25))]
    first = chord(*(row[0] for row in exceptional), *(row[2] for row in exceptional))
    norm = cyclotomic_norm(first)
    require(first != ZERO and 0 < abs(norm) <= 3**80, "exceptional minor or norm bound failed")
    p_small, g_small = 193, 125
    zeros = sum(
        evaluate_ring(first, pow(g_small, j, p_small), p_small) == 0 for j in range(1, 64, 2)
    )
    require(
        evaluate_ring(first, g_small, p_small) == 0
        and evaluate_ring(first, pow(g_small, -1, p_small), p_small) == 0,
        "inverse contacts failed",
    )
    require(zeros >= 2 and norm % p_small**zeros == 0, "norm nullity divisibility failed")
    same = [symmetric(t) for t in ((0, 1, 9), (37, 50, 51), (35, 40, 63))]
    require(same[0][2] == same[1][2] == same[2][2], "products differ")
    sa = tuple(row[0] for row in same)
    se = chord(*(conjugate(x) for x in sa), *sa)
    sr = mul(zpower(16), se)
    sn = cyclotomic_norm(sr)
    require(
        conjugate(sr) == sr and evaluate_ring(se, g_small, p_small) == 0,
        "equal-product exceptional control failed",
    )
    require(
        isqrt(sn) ** 2 == sn
        and isqrt(sn) == 1386512
        and isqrt(sn) % p_small == 0
        and isqrt(sn) <= 3**56,
        "equal-product norm divisibility failed",
    )

    print(
        f"Norm control: characteristic={p_small} primitive_zeros={zeros} "
        f"nonzero_integer_norm={norm}",
        flush=True,
    )

    require(3**40 < 3**56 < 2**128 and (3**40) ** 2 == 3**80, "norm cutoff arithmetic failed")
    p = proth(65545, 116, 3)
    require(p == BUDGET_PRIME and p // 2**128 == 16, "wrong budget prime")
    require(proth(1, 16, 3) == 65537, "auxiliary prime certificate failed")
    require(proth(3, 6, 5) == 193 and proth(1, 8, 3) == 257, "small prime certificates failed")
    require(proth(1, 4, 3) == 17, "regression prime certificate failed")
    print(
        f"Algebra: integral lower witness; reciprocal and fixed-field identities; "
        f"3^56={3**56}; budget prime={p}",
        flush=True,
    )


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--small-fields",
        action="store_true",
        help="also census characteristics 193 and 257 (no transfer claim)",
    )
    args = parser.parse_args()
    algebra_regressions()
    # Exhaustive without symmetry versus the independent orbit implementation.
    census(8, 17, 3, 2, use_orbits=False)
    census(8, 17, 3, 2)
    census(16, 17, 3, 5)
    census(N, 65537, 3, 3)
    census(N, BUDGET_PRIME, 3, 3)
    if args.small_fields:
        census(N, 193, 5, 12)
        census(N, 257, 3, 9)
    print("PASS: cubic pencils only; unrestricted MCA predecessor remains open.", flush=True)


if __name__ == "__main__":
    main()
