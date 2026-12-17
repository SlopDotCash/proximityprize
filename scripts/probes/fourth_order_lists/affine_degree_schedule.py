"""Exact contact-adapted degree exclusions for the half-rate residual LIST sieve.

Standard-library verifier. The sole in-tree executable dependency is the
assertion-independent cone engine flag_count_722349.py. No numerical data
files, external code, floating-point optimizer, or disabled asserts are used.
See docs/research/proximity-gap/affine-degree-schedule.md for scope.
"""

import argparse
import json
from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, prod, comb
from pathlib import Path

if __package__:
    from . import flag_count_722349 as fc
else:
    import flag_count_722349 as fc

N, D, WGT = 2**30, 2**29 - 1, 11
A_DEFAULT = 722298000
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P_BLS // 2**128
REMAINING = 146759943553630590310599705471681762236
RHO, ORDER, W, V, LAST = 1750, 176750, 120492, 188109, 24727
b0, i, j, s, r, ell = (fc.LinearForm(e + (0,)) for e in fc.IDENTITY)
x = i + j + s + r
t = b0 + x
p = i + 2 * j + 3 * s + 4 * r


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


@cache
def moments(weight, degree, last, cap, k):
    box = [
        (0, degree),
        (0, weight),
        (0, weight),
        (0, weight),
        (0, last),
        (1, max(degree, weight, 1)),
    ]
    cuts = [t - degree, p - weight, t + x - cap]
    return tuple(fc.count(box, cuts + [ell - z], k) for z in (1, t, p))


@cache
def rank(order, weight, degree, last, cap, k):
    return fc.rank(order, weight, degree, last, ((1, 1, cap),), k)[2]


def direct(order, weight, degree, last, cap):
    Z = T = U = R = 0
    for bb, ii, jj, ss, rr in product(
        range(degree + 1),
        range(weight + 1),
        range(weight // 2 + 1),
        range(weight // 3 + 1),
        range(last + 1),
    ):
        xx = ii + jj + ss + rr
        tt, pp = bb + xx, ii + 2 * jj + 3 * ss + 4 * rr
        if tt > degree or pp > weight or tt + xx > cap:
            continue
        Z += 1
        T += tt
        U += pp
        gain = 0
        for delta in range(1, 4 * bb + 1):
            u = max((delta + 3) // 4, (delta - (last - rr) + 2) // 3)
            v = max(
                0, (delta - ii - u + 2) // 3, (delta - ii - u - (last - rr) + 1) // 2
            )
            g = max(0, delta - ii - jj - (weight - pp))
            if (
                u <= bb
                and tt + xx + u <= cap
                and g <= min(ss, last - rr)
                and u + v + g <= weight - pp
            ):
                gain = delta
        R += max(0, order - bb - gain)
    return Z, T, U, R


def small_checks():
    tests = 0
    for weight, degree, last, order in product((3, 5), (2, 4), (0, 1), (1, 3, 6)):
        for cap in (degree, degree + 1, 2 * degree):
            expected = direct(order, weight, degree, last, cap)
            for k in (101, 100003):
                actual = (
                    *moments(weight, degree, last, cap, k),
                    rank(order, weight, degree, last, cap, k),
                )
                require(
                    actual == expected,
                    ("direct small support", weight, degree, last, order, cap, k),
                )
            tests += 1
    print(
        "PASS direct enumeration",
        tests,
        "small supports, both specializations",
        flush=True,
    )
    return tests


def comparison(
    A, d, q, grade, cap, k, rho=RHO, order=ORDER, source=(W, V, LAST), weight=11
):
    W, V, LAST = source
    gamma, delta = A - D + 4, d * D - weight
    Z, T, U = moments(W, V, LAST, cap, k)
    Y, tt, uu = moments(W - weight, V - d, LAST - q, cap - grade, k)
    z = Z - Y
    require(0 < rho * z < Y, ("excess coefficient", d, q, grade))
    require(order > (rho + 1) * (d + weight), "positive local orders")
    left = (A * order - rho * (delta + gamma)) * z - D * (T - tt) + U - uu + delta * Y
    debits = [
        N
        * (
            rank(order - rho * g, W, V, LAST, cap, k)
            - rank(order - (rho + 1) * g, W - weight, V - d, LAST - q, cap - grade, k)
        )
        for g in range(d + weight + 1)
    ]
    worst = max(debits)
    surplus = left - worst
    denom = (order - rho) * z
    return {
        "Z": Z,
        "T": T,
        "U": U,
        "Y": Y,
        "Tprime": tt,
        "Uprime": uu,
        "z": z,
        "left": left,
        "debits": debits,
        "surplus": surplus,
        "excess_coefficient": Y - rho * z,
        "denominator": denom,
        "floor": surplus // denom,
        "worst_contacts": [g for g, v in enumerate(debits) if v == worst],
        "least_integer_marking": A - surplus // denom + (surplus % denom == 0),
    }


def matrix_rank(m, W, V, c, h, prime):
    exps = [
        e
        for e in product(range(V + 1), repeat=5)
        if sum(e) <= V
        and sum(j * e[j] for j in range(5)) <= W
        and e[4] <= c
        and sum(e) + sum(e[1:]) <= h
    ]
    basis = {}
    rank = 0
    for e in exps:
        terms = {}
        for ks in product(*(range(v + 1) for v in e[1:])):
            power = e[0] + sum(ks)
            out = (
                e[0] + e[1] - ks[0],
                ks[0] + e[2] - ks[1],
                ks[1] + e[3] - ks[2],
                ks[2] + e[4] - ks[3],
                ks[3],
            )
            coeff = prod(comb(v, k) for v, k in zip(e[1:], ks)) % prime
            if coeff:
                terms[(out, power)] = coeff
        for level in range(m):
            col = {
                (out, p + level): coeff
                for (out, p), coeff in terms.items()
                if p + level < m
            }
            while col:
                pivot = min(col)
                if pivot not in basis:
                    inv = pow(col[pivot], -1, prime)
                    basis[pivot] = {key: v * inv % prime for key, v in col.items()}
                    rank += 1
                    break
                z = col[pivot]
                for key, v in basis[pivot].items():
                    nv = (col.get(key, 0) - z * v) % prime
                    if nv:
                        col[key] = nv
                    elif key in col:
                        del col[key]
    return rank


def matrix_checks():
    cases = 0
    for degree, weight, last, order in product((2, 3), (3, 5), (0, 1), (2, 4)):
        for cap in (degree, degree + 1, 2 * degree):
            expected = rank(order, weight, degree, last, cap, 101)
            for prime in (2, 3, 101):
                actual = matrix_rank(order, weight, degree, last, cap, prime)
                require(
                    actual == expected,
                    (
                        "independent chart matrix",
                        degree,
                        weight,
                        last,
                        order,
                        cap,
                        prime,
                    ),
                )
                cases += 1
    print("PASS independent chart matrices", cases, flush=True)
    return cases


def schedule(d, q, grade):
    """Fixed supports; rounding of rho is part of the exact certificate."""
    if d == 25:
        b, den = 907500, 10000
        if grade <= 29:
            W, V, c = 587460, 980545, 123635
            h, frac = (1325000 if grade <= 26 else 1275000), 9800
        elif grade <= 32:
            W, V, c = 577460, 980545, 118635
            h, frac = (1250000, 9950) if grade == 32 else (1267500, 9900)
            if (q, grade) == (2, 32):
                h, b, frac, den = 1257000, 907750, 99375, 100000
        else:
            W, V, c, h, frac = 587460, 980545, 123635, 1225000, 9999
    elif d == 26:
        scale = 5 if (q, grade) == (2, 34) else 1
        W, V, c, h, b, frac, den = (
            scale * 118992,
            scale * 191109,
            scale * 24477,
            scale * (255000 if grade <= 33 else 245000),
            scale * 180000,
            9775,
            10000,
        )
    elif d == 27:
        W, V, c = 120492, 188109, 24727
        h = 255000 if grade <= 31 else 245000
        b = 178000 if 32 <= grade <= 34 else 180000
        frac, den = 99, 100
    elif d == 28:
        return (120492, 188109, 24727, 255000 if grade <= 32 else 245000, 176750, 1750)
    else:
        raise ValueError(("unsupported degree", d))
    Z, _, _ = moments(W, V, c, h, 101)
    Y, _, _ = moments(W - 11, V - d, c - q, h - grade, 101)
    rho = frac * Y // (den * (Z - Y))
    return W, V, c, h, b, rho


def verify(
    A,
    degrees=(25, 26, 27, 28),
    q_values=(1, 2),
    grade_values=None,
    controls=True,
    require_unpriced=True,
    *,
    dual=None,
    choose=schedule,
):
    require(722000000 <= A <= N, "residual marking range")
    report = {
        "hits": A,
        "weight": 11,
        "degrees": degrees,
        "scope": "Regular residual factors supplied by residual-synthesis; joint LIST only; no whole-list endpoint.",
        "required_population": REMAINING,
        "rows": [],
    }
    if controls:
        report["direct_controls"] = small_checks()
        report["matrix_controls"] = matrix_checks()
    for d in degrees:
        grades = range(d, d + 12) if grade_values is None else grade_values
        for q in q_values:
            for grade in grades:
                require(
                    d in (25, 26, 27, 28) and q in (1, 2) and d <= grade <= d + 11,
                    "case range",
                )
                W, V, c, h, b, rho = choose(d, q, grade)
                require(
                    4 * c <= W <= V < D + 1 - 2600 and h >= V, "source degree guards"
                )
                require(
                    4 * (c - q) <= W - 11 <= V - d and h - grade >= V - d,
                    "multiplier guards",
                )
                require(
                    b * N + 5 < BUDGET and 6 * A >= N and 10 * (A - D - 1) >= N,
                    "regular witness guards",
                )
                row = comparison(A, d, q, grade, h, 101, rho, b, (W, V, c))
                require(
                    row == comparison(A, d, q, grade, h, 100003, rho, b, (W, V, c)),
                    ("two specializations", d, q, grade),
                )
                if dual is not None:
                    row = dual(row, A, d, rho, b)
                if require_unpriced:
                    require(
                        row["surplus"] > 0,
                        ("strict exclusion", A, d, q, grade, row["floor"]),
                    )
                cost = ceil(
                    Fraction(8, 3)
                    * (D + 81) ** 3
                    * Fraction(fc.phi288(d, 12, d, 11, V, W), 288)
                )
                require(
                    cost < REMAINING < BUDGET < P_BLS,
                    "regular population and characteristic",
                )
                row.update(
                    degree=d,
                    q=q,
                    grade=grade,
                    support=[W, V, c, h],
                    order=b,
                    rho=rho,
                    charge=cost,
                )
                report["rows"].append(row)
                print(
                    "PASS" if row["surplus"] > 0 else "COUNTED (unpriced failure)",
                    d,
                    q,
                    grade,
                    "floor",
                    row["floor"],
                    "rho",
                    rho,
                    "contact",
                    row["worst_contacts"],
                    flush=True,
                )
    expected = {
        (d, q, g)
        for d in degrees
        for q in q_values
        for g in (range(d, d + 12) if grade_values is None else grade_values)
    }
    require(
        {(r["degree"], r["q"], r["grade"]) for r in report["rows"]} == expected,
        "case coverage",
    )
    report["complete_degrees"] = (
        list(degrees) if q_values == (1, 2) and grade_values is None else []
    )
    report["least_integer_marking"] = max(
        r["least_integer_marking"] for r in report["rows"]
    )
    endpoint = report["least_integer_marking"]
    require(
        endpoint >= 722000000 and 6 * endpoint >= N and 10 * (endpoint - D - 1) >= N,
        "endpoint guards",
    )
    for row in report["rows"]:
        row["endpoint_surplus"] = row["surplus"] - (A - endpoint) * row["denominator"]
        require(row["endpoint_surplus"] > 0, "endpoint strictness")
    require(
        any(r["endpoint_surplus"] <= r["denominator"] for r in report["rows"]),
        "fixed-support predecessor fails",
    )
    report["unpriced_positive_at_reference"] = all(
        r.get("original_surplus", r["surplus"]) > 0 for r in report["rows"]
    )
    report["least_floor"] = min(r["floor"] for r in report["rows"])
    report["maximum_charge"] = max(r["charge"] for r in report["rows"])
    print("PASS summary", {k: v for k, v in report.items() if k != "rows"}, flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--hits", type=int, default=A_DEFAULT)
    parser.add_argument("--degree", type=int, choices=(25, 26, 27, 28), action="append")
    parser.add_argument("--last-degree", type=int, choices=(1, 2))
    parser.add_argument("--grade", type=int)
    parser.add_argument("--skip-controls", action="store_true")
    parser.add_argument("--report")
    args = parser.parse_args()
    report = verify(
        args.hits,
        tuple(args.degree or (25, 26, 27, 28)),
        (args.last_degree,) if args.last_degree else (1, 2),
        [args.grade] if args.grade is not None else None,
        not args.skip_controls,
    )
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
