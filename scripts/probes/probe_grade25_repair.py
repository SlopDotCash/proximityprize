"""Joint LIST coefficient comparisons on the full-degree boundary at d=25.

There are two independent reasons for the contact cap at a nonzero
coefficient. The shortest top-length case uses the zero-offset loss band.
The maximizing-grade case uses the homogeneous part of the free chart.
"""

from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

from scripts.probes import probe_retained_boundary as parent
from scripts.probes.fourth_order_lists import graded_eleven as ge
from scripts.probes.fourth_order_lists import twelve_weight_specific as tw

N, D, require = parent.N, parent.D, parent.require


def top(A, w, q, mu, r=9, *, maximal=False):
    """Use length r from the selected coefficient or a grade maximizer."""
    d = 25
    require(
        __debug__ and 722000000 <= A <= N and w in (11, 12) and q in (1, 2),
        "top parameters",
    )
    if maximal:
        pairs = [
            (t, x)
            for t in range(d + 1)
            for x in range(min(w, t) + 1)
            if 3 * t + 2 * x == mu
        ]
        require(len(pairs) == 1 and pairs[0][1] == r, "unique maximizing shape")
        degree = pairs[0][0]
    else:
        degree = d
        bands = ge.late.hh.BANDS if w == 11 else tw.BANDS
        require(
            3 <= r <= w and bands[r][0] == r and 75 + 2 * r <= mu <= 75 + 2 * w,
            "top grade and loss",
        )
    exceptional = (d - degree) * D
    require(0 <= exceptional < N, "coefficient root budget")
    W, V, c, b, H = 577460, 980545, 118635, 907750, 3420000
    caps = ((3, 2, H),)
    Z = parent.moments(W, V, c, caps, 101)[0]
    Y = parent.moments(W - w, V - d, c - q, ((3, 2, H - mu),), 101)[0]
    require(0 < Y < Z, "source dimensions")
    rho = 99 * Y // (100 * (Z - Y))

    def board(k):
        return parent.comparison(A, d, w, q, (W, V, c, caps), (b, rho), (mu,), k)

    rec = board(101)
    require(rec == board(100003), "two exact specializations")
    costs = rec["costs"]
    sigma = rec["excess_coefficient"]
    j = degree - r
    maximum = max(costs)
    reduced = max(costs[: j + 1])
    price = min(sigma, maximum - reduced)
    require(0 < price <= sigma and len(costs) == d + w + 1, "price positivity")
    require(all(x <= maximum - price for x in costs[: j + 1]), "all low contacts")
    plain = rec["left"] - N * maximum
    surplus = plain + (N - exceptional) * price
    slope = rec["denominator"]
    require(
        surplus > 0 and slope == (b - rho) * (Z - Y) > 0,
        ("top strictness", w, q, r, mu, surplus),
    )
    endpoint = A - (surplus - 1) // slope
    charge = ceil(
        F(8, 3) * (D + 81) ** 3 * F(parent.j.a.fc.phi288(d, w + 1, d, w, V, W), 288)
    )
    require(0 < charge < parent.REGULAR, "one section")
    return {
        "d": d,
        "degree": d,
        "w": w,
        "q": q,
        "r": r,
        "grade": mu,
        "top_degree": j,
        "maximal": maximal,
        "exceptional": exceptional,
        "maximum": maximum,
        "reduced": reduced,
        "price": price,
        "plain": plain,
        "surplus": surplus,
        "denominator": slope,
        "margin": surplus // slope,
        "least_integer_marking": endpoint,
        "charge": charge,
        "raw": rec,
    }


def degree25(A):
    """Retain every Newton and signed success, then cover each remaining full partition."""
    old = ge.Replay.candidates

    def candidates(self, d, r, p):
        for rr, part, sp, co in parent.DEGREE25_PRICES:
            if (r, p) == (rr, part):
                yield [list(sp), -1, [list(co)], "exact"]
        yield from old(self, d, r, p)

    with patch.object(ge.Replay, "candidates", candidates):
        rows, used = ge.verify(A, degrees=(25,), search=True)
    require(len(rows) == 1 and rows[0]["retained"] == 2219, "retained census")
    row = rows[0]
    pending = row["failed"]
    require(2 * len(used) == row["signed_comparisons"], "signed inventory")
    covered = []
    for d, r, part, mu, *_ in pending:
        require(
            d == 25 and r + sum(part) == d and r >= 7,
            ("uncovered coefficient", d, r, part, mu),
        )
        for q in (1, 2):
            rec = top(A, 11, q, mu, r)
            rec["part"] = part
            covered.append(rec)
            print(
                "PASS leading coefficient",
                q,
                r,
                mu,
                rec["least_integer_marking"],
                flush=True,
            )
    require(len(covered) == 2 * len(pending), "both last degrees")
    row["prior_signed_comparisons"] = row["signed_comparisons"]
    row["top_comparisons"] = len(covered)
    row["signed_comparisons"] += len(covered)
    row["prior_charge"] = row["charge"]
    row["charge"] = max([row["charge"]] + [r["charge"] for r in covered])
    # Every failed trial remains in replaced beside its two strict alternatives.
    row["failed"] = []
    require(row["charge"] < parent.REGULAR, "combined charge")
    print("PASS degree 25", row, flush=True)
    return {"hits": A, "rows": rows, "used": used, "replaced": pending, "top": covered}
