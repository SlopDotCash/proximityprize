"""Exclude the two actual degree-28 residual LIST triples at 722 million hits.

One support per actual grade pair, using two intersected gradings where needed.
Standard library plus affine_multigrade and its exact cone dependency.
"""

import argparse
import json
from pathlib import Path

if __package__:
    from . import affine_multigrade as a
else:
    import affine_multigrade as a

A = 722298000
TARGET = 722000000


def single(nu):
    if nu <= 30:
        return (120492, 188109, 24727, 176750, 1750, ((1, 1, 255000),))
    if nu == 31 or nu == 39:
        return (
            118992,
            187109,
            24977,
            178250,
            1795 if nu == 31 else 1765,
            ((1, 1, 240000 + 2000 * (39 - nu)),),
        )
    a.require(nu in (37, 38), "single-grade schedule")
    return (117492, 189109, 24227, 178750, 1780, ((1, 1, 245500 + 2000 * (35 - nu)),))


def weighted(q, mu):
    if q == 1:
        W, V, c, H, b, limit = (
            118117,
            190359,
            23227,
            676000 + 1500 * (95 - mu),
            179125,
            1788,
        )
    else:
        W, V, c, H, b, limit = (
            118367,
            190359,
            21727,
            668500 + 1500 * (98 - mu),
            179125,
            1778,
        )
    Z, _, _ = a.moments(W, V, c, ((3, 2, H),), 101)
    Y, _, _ = a.moments(W - 11, V - 28, c - q, ((3, 2, H - mu),), 101)
    rho = min(limit, 99 * Y // (100 * (Z - Y)))
    return W, V, c, b, rho, ((3, 2, H),)


def double(nu, mu):
    W, V, c, b, rho = 593085, 951795, 121135, 896875, 8940
    h = 5 * (253500 + 2000 * (35 - nu))
    H = 5 * (673000 + 1500 * (97 - mu))
    if mu == 98 and nu in (35, 36):
        W, V, c, b, rho, h, H = (
            4 * v for v in (593085, 953045, 121135, 896875, 8925, 1275000, 3350000)
        )
    elif nu == 36 and mu in (99, 100):
        W, V, c, b, rho = 593710, 954295, 121135, 898125, 8925
        h = 1265000
        H = 3335000 + 7500 * (99 - mu)
    return W, V, c, b, rho, ((1, 1, h), (3, 2, H))


def selected(q, nu, mu):
    if q == 2:
        return ("weighted", q, mu)
    if nu <= 31 or nu >= 37:
        return ("single", q, nu)
    if mu <= 92 or mu >= 102:
        return ("weighted", q, mu)
    return ("double", q, nu, mu)


def verify(controls=True):
    report = {
        "reference_hits": A,
        "hits": TARGET,
        "scope": "Both q=1,2, w=11, actual d=28 regular residual JOINT LIST triples. Not a whole-list endpoint.",
        "rows": [],
    }
    if controls:
        report["controls"] = a.controls()
    pairs = {
        (q, nu, mu)
        for q in (1, 2)
        for nu in range(28, 40)
        for mu in range(84, 107)
        if 3 * nu - 11 <= mu <= 2 * nu + 28
    }
    a.require(len(pairs) == 104, "grade-pair coverage")
    keys = sorted({selected(*pair) for pair in pairs})
    lookup = {}
    for key in keys:
        mode, q, *grades = key
        if mode == "single":
            spec = single(*grades)
        elif mode == "weighted":
            spec = weighted(q, *grades)
        else:
            spec = double(*grades)
        row = a.checked(A, 28, q, tuple(grades), spec)
        price = row["priced"]
        at_target = price["surplus"] - (A - TARGET) * price["slope"]
        a.require(at_target > 0, ("strict target", key, price["endpoint"]))
        row.update(key=key, target_surplus=at_target)
        lookup[key] = row
        report["rows"].append(row)
        print(
            "PASS",
            key,
            "crossing",
            price["endpoint"],
            "margin",
            (at_target // price["slope"]),
            flush=True,
        )
    double_pairs = {key[2:] for key in keys if key[0] == "double"}
    expected = (
        {(33, mu) for mu in (93, 94)}
        | {(34, mu) for mu in range(93, 97)}
        | {(35, mu) for mu in range(94, 99)}
        | {(36, mu) for mu in range(97, 101)}
    )
    a.require(
        double_pairs == expected and len(expected) == 15, "fifteen double-grade cases"
    )
    report["coverage"] = [
        {"pair": pair, "key": selected(*pair)} for pair in sorted(pairs)
    ]
    report["maximum_charge"] = max(row["charge"] for row in report["rows"])
    report["largest_crossing"] = max(
        row["priced"]["endpoint"] for row in report["rows"]
    )
    report["least_normalized_margin"] = min(
        row["target_surplus"] // row["priced"]["slope"] for row in report["rows"]
    )
    a.require(
        report["maximum_charge"] < a.REMAINING, "one alternative section per factor"
    )
    print(
        "VERIFIED degree-28 residual exclusion",
        {k: v for k, v in report.items() if k not in ("rows", "coverage")},
        flush=True,
    )
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    report = verify()
    if args.report:
        args.report.write_text(
            json.dumps(report, indent=2, default=a.json_default) + "\n"
        )


if __name__ == "__main__":
    main()
