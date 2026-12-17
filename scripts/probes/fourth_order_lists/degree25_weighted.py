"""Complete weight-eleven actual-degree-25 exclusion using 3t+2x.

One weighted support per actual grade. All contacts and two exact cone
specializations are replayed; no saved numerical report is loaded.
"""

import argparse
import json
from pathlib import Path

if __package__:
    from . import affine_multigrade as a
else:
    import affine_multigrade as a
A = 722298000
TARGET = 722283000


def schedule(q, mu):
    W, V, c, b = 577460, 980545, 118635, 907750
    H = 3480000 if mu <= 84 else 3450000 if mu <= 88 else 3420000
    Z, _, _ = a.moments(W, V, c, ((3, 2, H),), 101)
    Y, _, _ = a.moments(W - 11, V - 25, c - q, ((3, 2, H - mu),), 101)
    rho = 99 * Y // (100 * (Z - Y))
    return W, V, c, b, rho, ((3, 2, H),)


def verify():
    report = {
        "reference_hits": A,
        "hits": TARGET,
        "scope": "Both q=1,2, weight 11, actual degree 25 regular residual JOINT LIST triples. Not a whole-list endpoint.",
        "controls": a.controls(),
        "rows": [],
    }
    for q in (1, 2):
        for mu in range(75, 98):
            row = a.checked(A, 25, q, (mu,), schedule(q, mu))
            r = row["priced"]
            F = r["surplus"] - (A - TARGET) * r["slope"]
            a.require(F > 0, ("strict degree-25 target", q, mu, r["endpoint"]))
            row["target_surplus"] = F
            report["rows"].append(row)
            print(
                "PASS weighted25",
                q,
                mu,
                "crossing",
                r["endpoint"],
                "margin",
                F // r["slope"],
                flush=True,
            )
    a.require(
        {(r["q"], r["grades"][0]) for r in report["rows"]}
        == {(q, mu) for q in (1, 2) for mu in range(75, 98)},
        "complete degree-25 grade range",
    )
    endpoint = max(r["priced"]["endpoint"] for r in report["rows"])
    a.require(722000000 <= endpoint <= TARGET, "residual endpoint")
    for row in report["rows"]:
        r = row["priced"]
        row["endpoint_surplus"] = r["surplus"] - (A - endpoint) * r["slope"]
        a.require(row["endpoint_surplus"] > 0, "strict endpoint")
    a.require(
        any(r["endpoint_surplus"] <= r["priced"]["slope"] for r in report["rows"]),
        "selected schedule predecessor",
    )
    report["endpoint"] = endpoint
    report["maximum_charge"] = max(r["charge"] for r in report["rows"])
    print(
        "VERIFIED degree25 weighted exclusion",
        {k: v for k, v in report.items() if k != "rows"},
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
