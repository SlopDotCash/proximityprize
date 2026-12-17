#!/usr/bin/env python3
"""Exact trace and norm checks for arbitrary dyadic cubic locator rows.

Standard library only; no floating point and no probabilistic certificates.
The universal theorems are written proofs in pp26-sharpheight.md. The small
exhaustive census is an implementation regression, not a substitute for them.
Primality of the three production fields is an existing repository input.
"""

import argparse
import json
from itertools import combinations, permutations
from math import gcd
import random

FIELDS = {
    "p1": 2**30 * (2**128 + 192) + 1,
    "p2": 2**30 * (2**129 + 13) + 1,
    "bls": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def mul(a, b):
    """Multiplication modulo X^d+1, with d a power of two."""
    d = len(a)
    require(len(b) == d, "ring dimensions")
    c = [0] * d
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j
                    c[k % d] += x * y * (1 if k < d else -1)
    return c


def cyclotomic_norm(a):
    """Exact norm by the tower: (E+XO)(E-XO)=E^2-Y O^2."""
    d = len(a)
    require(d > 0 and d & (d - 1) == 0, "dyadic dimension")
    if d == 1:
        return a[0]
    even = mul(a[::2], a[::2])
    odd = mul(a[1::2], a[1::2])
    shifted = [-odd[-1]] + odd[:-1]
    return cyclotomic_norm([u - v for u, v in zip(even, shifted)])


def monomial(m, exponent):
    e = exponent % m
    a = [0] * (m // 2)
    a[e % (m // 2)] = 1 if e < m // 2 else -1
    return a


def conjugate(a):
    m = 2 * len(a)
    out = [0] * len(a)
    for j, v in enumerate(a):
        e = (-j) % m
        out[e % len(a)] += v * (1 if e < len(a) else -1)
    return out


def signed_sum(m, positive, negative=()):
    a = [0] * (m // 2)
    for signs, exponents in ((1, positive), (-1, negative)):
        for exponent in exponents:
            e = exponent % m
            a[e % len(a)] += signs * (1 if e < len(a) else -1)
    return a


def energy(a):
    # Normalized Galois trace of a*conjugate(a), by power-basis orthogonality.
    return sum(x * x for x in a)


def coefficient_terms(t):
    a, b, c = t
    # Suppressing alternating column signs does not affect ranks or norm sizes.
    return ((0,), (a, b, c), (a + b, a + c, b + c), (a + b + c,))


def minor(m, triples, columns):
    rows = [coefficient_terms(t) for t in triples]
    q = len(rows)
    require(len(columns) == q, "square minor")
    out = [0] * (m // 2)
    for perm in permutations(range(q)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(q) for j in range(i + 1, q))
        terms = [0]
        for i, j in enumerate(perm):
            terms = [u + v for u in terms for v in rows[i][columns[j]]]
        for exponent in terms:
            e = exponent % m
            out[e % len(out)] += sign * (1 if e < len(out) else -1)
    return out


def evaluate(a, z, p):
    acc = 0
    for v in reversed(a):
        acc = (acc * z + v) % p
    return acc


def primitive_root(p, m):
    require(m >= 4 and m & (m - 1) == 0 and (p - 1) % m == 0, "root hypotheses")
    for base in range(2, p):
        z = pow(base, (p - 1) // m, p)
        if pow(z, m // 2, p) == p - 1:
            require(pow(z, m, p) == 1, "root order")
            return z
    raise ArithmeticError("missing primitive root")


def determinant_integer(a):
    """Independent fraction-free determinant for norm regression checks."""
    a = [row[:] for row in a]
    n, sign, divisor = len(a), 1, 1
    if n == 1:
        return a[0][0]
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        v = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * v - a[i][k] * a[k][j]
                require(num % divisor == 0, "Bareiss exact division")
                a[i][j] = num // divisor
            a[i][k] = 0
        divisor = v
    return sign * a[-1][-1]


def bounds():
    records = []
    for name, p in FIELDS.items():
        for m in (64, 128, 256, 512):
            d = m // 2
            z = primitive_root(p, m)
            triple = p**4 > 243**d
            arbitrary = 64 * p**2 > 48**d
            two_products = triple and 64 * p**2 > 32**d
            record = dict(
                field=name,
                order=m,
                root=z,
                all_rank_at_most_three=triple,
                arbitrary_rank=arbitrary,
                at_most_two_root_products=two_products,
                old_216_cutoff=p**2 > 216**d,
            )
            limit = 4096 * p**4 * 16**d
            cutoff = integer_nth_root(limit - 1, d)
            require(cutoff**d < limit <= (cutoff + 1) ** d, "trace-height strict cutoff")
            record["trace_height_at_most"] = cutoff
            records.append(record)
            print(json.dumps(record, sort_keys=True))
    expected = {"p1": 128, "p2": 128, "bls": 256}
    for name, m in expected.items():
        require(
            next(r for r in records if r["field"] == name and r["order"] == m)[
                "all_rank_at_most_three"
            ],
            "production three-row gain",
        )
    for name in ("p1", "p2"):
        require(
            next(r for r in records if r["field"] == name and r["order"] == 128)[
                "at_most_two_root_products"
            ],
            "production two-product gain",
        )


def trace_gram_height(m, triples):
    """16 times the squared norm-height after projecting away the monic column.

    H = 4 * average(projected column Gram); the returned integer is det(H).
    Orthogonality computes every entry by signed power-basis dot products.
    """
    require(len(triples) == 4, "trace Gram uses four rows")
    cols = [[signed_sum(m, coefficient_terms(t)[j]) for t in triples] for j in (1, 2, 3)]
    sums = [[sum(row[e] for row in col) for e in range(m // 2)] for col in cols]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    gram = [
        [
            4 * sum(dot(a, b) for a, b in zip(cols[i], cols[j])) - dot(sums[i], sums[j])
            for j in range(3)
        ]
        for i in range(3)
    ]
    height = determinant_integer(gram)
    require(height >= 0, "positive semidefinite trace Gram")
    return height, gram


def best_scaled_trace_height(m, triples):
    """Minimize the trace bound over every common scaling, using correlations.

    Scaling roots by z^a multiplies column j by z^(j*a). Only three
    off-diagonal trace entries vary. No Galois multiplier is discarded.
    """
    rows = [coefficient_terms(t) for t in triples]
    correlations = {}
    for j in (1, 2, 3):
        for k in range(j, 4):
            positive, negative = [], []
            for r in range(4):
                for u in rows[r][j]:
                    for v in rows[r][k]:
                        positive.extend([v - u] * 4)
            for r in range(4):
                for t in range(4):
                    for u in rows[r][j]:
                        for v in rows[t][k]:
                            negative.append(v - u)
            correlations[j, k] = signed_sum(m, positive, negative)
    best = None
    for shift in range(m):
        gram = [[0] * 3 for _ in range(3)]
        for (j, k), q in correlations.items():
            e = (-(k - j) * shift) % m
            v = q[e % (m // 2)] * (1 if e < m // 2 else -1)
            gram[j - 1][k - 1] = gram[k - 1][j - 1] = v
        height = determinant_integer(gram)
        require(height >= 0, "scaled positive semidefinite Gram")
        if best is None or height < best[0]:
            best = height, shift, gram
    return best


def integer_nth_root(n, k):
    lo, hi = 0, 1 << ((n.bit_length() + k - 1) // k)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**k <= n else lo


def check_configuration(m, triples):
    """Certify a supplied arbitrary quartet at every conjugate, without sampling."""
    require(m >= 4 and m & (m - 1) == 0, "dyadic order")
    require(
        len(triples) == 4
        and all(
            len(t) == 3 and len(set(t)) == 3 and all(isinstance(x, int) and 0 <= x < m for x in t)
            for t in triples
        ),
        "four distinct-site triples in the declared exponent range",
    )
    anchor = triples[0][0]
    divisor = gcd(m, *(x - anchor for t in triples for x in t))
    conductor = m // divisor
    require(conductor >= 4, "three distinct sites need conductor at least four")
    normalized = [tuple(((x - anchor) % m) // divisor for x in t) for t in triples]
    unscaled_height, _ = trace_gram_height(conductor, normalized)
    height, scale, gram = best_scaled_trace_height(conductor, normalized)
    scaled = [tuple((x + scale) % conductor for x in t) for t in normalized]
    require(trace_gram_height(conductor, scaled) == (height, gram), "selected scaling replay")
    d = conductor // 2
    f = minor(conductor, normalized, (0, 1, 2, 3))
    norm = abs(cyclotomic_norm(f))
    require(16**d * norm**2 <= height**d, "projected Gram norm inequality")
    result = dict(
        scope="full_four_by_four_minor",
        order=m,
        conductor=conductor,
        normalized_triples=normalized,
        trace_scale=scale,
        unscaled_trace_height=unscaled_height,
        trace_gram=gram,
        trace_height=height,
        coefficient_energy=energy(f),
        determinant_coefficients=f,
        determinant_norm=norm,
        complex_dependent=not any(f),
        fields={},
    )
    for name, p in FIELDS.items():
        require((p - 1) % m == 0, "field contains requested subgroup")
        by_height = 4096 * p**4 * 16**d > height**d
        by_energy = 4096 * p**4 > energy(f) ** d
        # If norm is nonzero, p not dividing it excludes every prime above p.
        by_norm = norm == 0 or norm % p != 0
        require(not (by_height or by_energy) or by_norm, "sufficient test versus exact norm")
        result["fields"][name] = dict(
            trace_certified=by_height,
            energy_certified=by_energy,
            all_conjugates_certified=by_height or by_energy or by_norm,
        )
    print(json.dumps(result, sort_keys=True))


def verify_minor_bounds(m, triples):
    d = m // 2
    products = [sum(t) % m for t in triples]
    if len(triples) == 3:
        f = minor(m, triples, (0, 1, 3))
        g = minor(m, triples, (0, 2, 3))
        rhs = mul(monomial(m, -sum(products)), g)
        require(conjugate(f) == [-x for x in rhs], "three-minor reciprocity")
        require(cyclotomic_norm(f) ** 2 <= 81**d, "three-row unequal-product bound")
        if len(set(products)) == 1:
            h = minor(m, triples, (0, 1, 2))
            require(cyclotomic_norm(h) ** 2 <= 243**d, "three-row equal-product bound")
    else:
        f = minor(m, triples, (0, 1, 2, 3))
        norm = abs(cyclotomic_norm(f))
        require(conjugate(f) == mul(monomial(m, -sum(products)), f), "four-minor reciprocity")
        require(norm <= 48**d, "four-row general norm bound")
        height, _ = trace_gram_height(m, triples)
        require(16**d * norm**2 <= height**d, "projected Gram norm bound")
        require(norm % 64 == 0, "four-row ramified valuation")
        if len(set(products)) <= 2:
            require(norm <= 32**d, "four-row two-product norm bound")


def self_test():
    rng = random.Random(260712)
    norm_checks = 0
    for m in (4, 8, 16, 32):
        for _ in range(20):
            a = [rng.randrange(-3, 4) for _ in range(m // 2)]
            cols = [mul(a, monomial(m, j)) for j in range(m // 2)]
            matrix = [list(row) for row in zip(*cols)]
            require(
                cyclotomic_norm(a) == determinant_integer(matrix),
                "tower versus multiplication norm",
            )
            norm_checks += 1
    trace_checks = pair_checks = 0
    for m in (4, 8, 16, 32):
        for t in combinations(range(m), 3):
            require(energy(signed_sum(m, t)) <= 3, "distinct three-root trace bound")
            trace_checks += 1
        # Multiplication by z^c makes every product one, as 3 is odd.
        same_product = [t for t in combinations(range(m), 3) if sum(t) % m == 0]
        for a, b in combinations(same_product, 2):
            require(energy(signed_sum(m, a, b)) <= 8, "equal-product difference trace bound")
            pair_checks += 1
    scaling_checks = 0
    for m in (4, 8, 16, 32):
        for _ in range(3):
            ts = [tuple(rng.sample(range(m), 3)) for _ in range(4)]
            expected = []
            for shift in range(m):
                translated = [tuple((x + shift) % m for x in t) for t in ts]
                h, gram = trace_gram_height(m, translated)
                expected.append((h, shift, gram))
                scaling_checks += 1
            require(best_scaled_trace_height(m, ts) == min(expected), "all scaling correlations")
    minor_checks = 0
    for m in (8, 16, 32, 64, 128, 256):
        fixed = [t for t in combinations(range(m), 3) if sum(t) % m == 0]
        for _ in range(32):
            triples = [tuple(rng.sample(range(m), 3)) for _ in range(4)]
            verify_minor_bounds(m, triples[:3])
            verify_minor_bounds(m, triples)
            equal = rng.sample(fixed, 3)
            verify_minor_bounds(m, equal)
            # Three equal products plus a fourth; two equal pairs.
            verify_minor_bounds(m, equal + [triples[3]])
            pair = rng.sample(fixed, 2)
            shift = rng.randrange(1, m)
            shifted = [tuple((x + shift) % m for x in t) for t in rng.sample(fixed, 2)]
            verify_minor_bounds(m, pair + shifted)
            minor_checks += 5
    # The universal 48 norm height is sharp; lowering it without a structural
    # qualification cannot work, although this low-conductor example is safe.
    cyclic = [tuple((j + s) % 8 for j in (0, 1, 3)) for s in (0, 2, 4, 6)]
    f = minor(8, cyclic, (0, 1, 2, 3))
    require(abs(cyclotomic_norm(f)) == 48**4, "sharp norm-height example")
    # Refutes the tempting stronger claim that coefficient energy <=48^2.
    counter = [(11, 2, 4), (3, 10, 12), (0, 14, 7), (15, 8, 6)]
    f = minor(16, counter, (0, 1, 2, 3))
    require(energy(f) == 4864 and energy(f) > 48**2, "energy counterexample")
    require(
        gcd(16, *(x - counter[0][0] for t in counter for x in t)) == 1,
        "counterexample has conductor 16 after common scaling",
    )
    print(
        json.dumps(
            dict(
                self_test="passed",
                independent_norm_checks=norm_checks,
                three_root_trace_checks=trace_checks,
                equal_product_pair_checks=pair_checks,
                minor_regressions=minor_checks,
                scaling_regressions=scaling_checks,
                false_energy_bound_counterexample=counter,
                counterexample_energy=energy(f),
            ),
            sort_keys=True,
        )
    )


def census(m=8, size=4):
    """Every unordered collection of size 3 or 4, with no cyclic restriction."""
    require(m in (4, 8), "this regression census is deliberately restricted to order 4 or 8")
    require(size in (3, 4), "census row count")
    roots = {name: primitive_root(p, m) for name, p in FIELDS.items()}
    rows = list(combinations(range(m), 3))
    total = complex_dependent = two_products = 0
    for ts in combinations(rows, size):
        fs = [minor(m, ts, cols) for cols in combinations(range(4), size)]
        dependent = not any(any(f) for f in fs)
        complex_dependent += dependent
        two_products += len({sum(t) % m for t in ts}) <= 2
        for name, p in FIELDS.items():
            finite_dependent = not any(evaluate(f, roots[name], p) for f in fs)
            require(dependent == finite_dependent, f"rank mismatch {name}, {ts}")
        verify_minor_bounds(m, ts)
        total += 1
    print(
        json.dumps(
            dict(
                census="passed",
                order=m,
                rows=size,
                configurations=total,
                dependent_configurations=complex_dependent,
                at_most_two_products=two_products,
                fields=list(FIELDS),
            ),
            sort_keys=True,
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--bounds", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--census", action="store_true")
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--rows", type=int, choices=(3, 4), default=4)
    parser.add_argument("--triples", help="JSON array of four exponent triples")
    args = parser.parse_args()
    if args.self_test or not (args.bounds or args.census or args.triples):
        self_test()
    if args.bounds:
        bounds()
    if args.census:
        census(args.order, args.rows)
    if args.triples:
        check_configuration(args.order, json.loads(args.triples))


if __name__ == "__main__":
    main()
