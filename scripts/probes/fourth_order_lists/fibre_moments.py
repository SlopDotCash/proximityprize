"""Quadratic moment certificates with marked full-fibre incidence prices.

The group-mean degree bound is charged on marked sites (coefficient of x),
not on all sites. See fibre-moments.md. Exact arithmetic, explicit errors.
"""

from fractions import Fraction as F
from . import signed_7225 as signed

N, D, M = signed.N, signed.D, signed.M


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def states(r, p):
    return signed.states(r, p, -1, 0)


def row(r, p, co, hits, data=None):
    lam, ds, pairs = signed.nr.params(p)
    c0, s, Q, *y = co
    require(
        all(type(x) is int and (i == 1 or x >= 0) for i, x in enumerate(co)),
        "integer nonnegative prices",
    )
    require(len(y) == len(pairs) + len(ds) and Q > 0, "price dimensions")
    z = y[: len(pairs)]
    full = y[len(pairs) :]
    hp = list(full)
    bill = c0 * N + s * hits + F(Q * hits * hits, N) + D * sum(full)
    for v, (i, j) in zip(z, pairs):
        bill += v * ds[i] * (ds[j] - (i == j)) * D
        hp[i] += (ds[j] - (i == j)) * v
        hp[j] += (ds[i] - (i == j)) * v
    require(all(a <= b * M for a, b in zip(hp, lam)), "height absorption")
    data = states(r, p) if data is None else data
    for g, h, cc in data:
        C = c0 + M * h + sum(a * b for a, b in zip(z, cc[: len(pairs)]))
        T = s - M * g + sum(a * b for a, b in zip(full, cc[len(pairs) :]))
        require(
            C >= 0 and C + T + Q >= 0 and (T >= 0 or T <= -2 * Q or T * T <= 4 * Q * C),
            ("local quadratic", r, p, g, h, cc),
        )
    return (r + sum(p) - 1) * D + hits - 6 - bill / M, F(Q, M), len(data)


SOURCE = (320000, 237343, 429370, 44154, 1502283)
CERTIFICATES = {
    (8, (1,) * 8 + (2,) * 3): [
        10776344520,
        -26920200000,
        33360000000,
        32400000,
        180800000,
        89200000,
        0,
        49400000,
    ],
    (6, (1,) * 11 + (2,) * 3): [
        12417049589,
        -31469880000,
        36570000000,
        28781846,
        111826316,
        136500000,
        8100000,
        400000,
    ],
    (4, (4,) * 5): [12197580214, -31514400000, 36800000000, 448500000, 0],
}


def controls():
    """Exact finite algebra controls; no inference to production from a small field."""
    p = 97
    D0 = 2
    sites = [x for x in range(p) if pow(x, 6, p) == 1]
    require(len(sites) == 6, "six-root control")
    # F=Y^3+X^6-1 is squarefree over F_p(X), of weighted height 3D0.
    # Every specialization on these sites is Y^3; its group mean is zero.
    require(len(sites) > D0, "mean exclusion is necessary")
    matching = [x for x in sites if (x * x - 1) % p == 0]
    require(len(matching) == D0, "non-mean degree bound is sharp")
    checks = 0
    # Exhaustive scalar averaging controls, including nonuniform convex weights.
    from itertools import product

    for n in range(1, 7):
        subsets = [mask for mask in range(1 << n) if mask.bit_count() <= D0]
        for masks in product(subsets, repeat=2):
            for numerator in range(4):
                weights = (F(numerator, 3), F(3 - numerator, 3))
                marked = sum(weights[j] * masks[j].bit_count() for j in range(2))
                require(marked <= D0, "marked incidence averaging")
                checks += 1
    return checks


def main():
    import argparse
    import json
    from pathlib import Path
    from unittest.mock import patch
    from . import curvature_descent as cd

    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--agreements", type=int, default=722298000)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "inherited exact engines require enabled assertions")
    require(722000000 <= args.agreements <= 722349000, "marking range")
    signed.nr.nm.bands(2)
    signed.tr.bands()
    control_count = controls()
    out = []
    with patch.object(cd.ep.hl, "count", signed.dp.cached_counter()):
        src = cd.source(SOURCE, args.agreements)
        for (r, p), co in CERTIFICATES.items():
            d = r + sum(p)
            B, Q, count = row(r, p, co, args.agreements)
            seq = cd.schedule(
                src,
                [(B, Q)],
                cd.mass(SOURCE, d, 9, 1, 3 * d + 2 * r),
                args.agreements,
                SOURCE[0],
            )
            require(bool(seq), ("fibre moment schedule", d, r, p))
            out.append(
                {
                    "degree": d,
                    "length": r,
                    "partition": list(p),
                    "prices": co,
                    "states": count,
                    "schedule": seq,
                }
            )
            print(
                "VERIFIED FIBRE MOMENT",
                d,
                r,
                "states",
                count,
                "sections",
                len(seq),
                flush=True,
            )
    if args.report:
        args.report.write_text(
            json.dumps(
                {"hits": args.agreements, "controls": control_count, "rows": out},
                indent=2,
            )
            + "\n"
        )
    print(
        "VERIFIED full-fibre states",
        sum(x["states"] for x in out),
        "averaging controls",
        control_count,
        flush=True,
    )


if __name__ == "__main__":
    main()
