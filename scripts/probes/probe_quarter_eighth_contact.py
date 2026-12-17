#!/usr/bin/env python3
"""Exact arithmetic for quarter-eighth-contact.md; the geometry remains written.

The order-eight certificate is replayed as integer combinations of Taylor rows.
No optimization solver or floating point is used in this verifier.
"""

import argparse
from collections import defaultdict
from contextlib import contextmanager
from fractions import Fraction as F
from math import ceil, lcm
from unittest.mock import patch

if __package__:
    import sys
    from pathlib import Path

    # Older arithmetic dependencies use sibling imports.
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        import probe_quarter_filtration_extension as prior
    finally:
        sys.path.pop(0)
else:
    import probe_quarter_filtration_extension as prior

if not __debug__:
    raise SystemExit("Run without -O or -OO")
# The imported reserved calculation sets the worker limit once.
contact, audit = prior.contact, prior.audit
r, old, q = prior.r, prior.old, prior.q
n, D, k = prior.n, prior.D, prior.k
GAIN = 38200
A = old.A - GAIN


@contextmanager
def configured():
    with patch.multiple(
        prior,
        GAIN=GAIN,
        A=A,
        PRIMARY_HEIGHT=2146,
        EXTENSION=22000000,
        EDGE=9 + F(22000000, D),
    ):
        with prior.configured():
            yield


def add_scaled(dest, source, scalar):
    for key, value in source.items():
        new = dest.get(key, 0) + scalar * value
        if new:
            dest[key] = new
        else:
            dest.pop(key, None)


def independent_rows(g, grade, *, joint_two=False, omit=()):
    """Expand powers by repeated sparse multiplication, without multinomials."""
    rows = defaultdict(dict)
    y = {(1, 1, 0, 0, 0): 1, (2, 0, 1, 0, 0): -1, (3, 0, 0, 1, 0): 1, (4, 0, 0, 0, 1): -1}
    powers = [{(0, 0, 0, 0, 0): 1}]
    for _ in range(grade):
        out = {}
        for a, v in powers[-1].items():
            for b, w in y.items():
                key = tuple(x + z for x, z in zip(a, b))
                if key[0] < g:
                    out[key] = out.get(key, 0) + v * w
        powers.append({a: b for a, b in out.items() if b})
    for j, ell in ((0, 0), (1, 0), (0, 1), (2, 0)):
        if j == 2 and not joint_two:
            continue
        for i in range(5 - 2 * j - 3 * ell):
            s = grade - i - j - ell
            if s < 0 or (i, j, ell) in omit:
                continue
            for a in range(g):
                source = (a, s, i, j, ell)
                for exps, value in powers[s].items():
                    key = tuple(x + z for x, z in zip(exps, (a, i, j, ell, 0)))
                    if key[0] < g:
                        rows[key][source] = value * 2**j * 6**ell
    return list(rows.values())


def eighth_certificates():
    """Verify the twelve implications 4a+s<8 for the v^4 coefficient."""
    checked, scales = 0, set()
    for s in range(8):
        source = [dict(row) for row in contact.chart_rows(8, s + 4, set())]
        independently = independent_rows(8, s + 4)
        canonical = lambda rows: sorted(tuple(sorted(row.items())) for row in rows)
        assert canonical(source) == canonical(independently)
        pivots = {}
        for index, row in enumerate(source):
            vector, certificate = dict(row), {index: F(1)}
            while vector:
                col = min(vector)
                scale = vector[col]
                if col not in pivots:
                    pivots[col] = (
                        {a: b / scale for a, b in vector.items()},
                        {a: b / scale for a, b in certificate.items()},
                    )
                    break
                pivot, combination = pivots[col]
                add_scaled(vector, pivot, -scale)
                add_scaled(certificate, combination, -scale)
        for a in range(2):
            if 4 * a + s >= 8:
                continue
            target = (a, s, 4, 0, 0)
            vector, certificate = {target: F(1)}, {}
            while vector:
                col = min(vector)
                assert col in pivots
                scale = vector[col]
                pivot, combination = pivots[col]
                add_scaled(vector, pivot, -scale)
                add_scaled(certificate, combination, scale)
            denominator = lcm(*(c.denominator for c in certificate.values()))
            result = {}
            for index, value in certificate.items():
                coefficient = value * denominator
                assert coefficient.denominator == 1
                add_scaled(result, source[index], coefficient.numerator)
            assert result == {target: denominator}
            assert 0 < denominator < q.P
            scales.add(denominator)
            checked += 1
    assert checked == 12 and scales == {1}
    print("order-eight integer certificates", checked, "scales", sorted(scales), flush=True)


def profile(h, slope, independent=False):
    V = 1769000
    W, L, H, U, K, mix = contact.W, contact.L, contact.H, contact.U, contact.K, contact.MIX
    m = contact.M
    caps = (W, L, V, H, U, K, mix)
    sub = (W - 4, L - 1, V - 11, H - h, U - 2, K - 1, mix - 3)
    N, J = old.sizes(*caps)
    P, Q = old.sizes(*sub)
    if independent:
        assert (N, J) == audit.alt.sizes(*caps)
        assert (P, Q) == audit.alt.sizes(*sub)
    gap = N - P
    den = (m + 5 * slope) * gap
    assert H - 214 > max(V, m + 6 * slope + W)
    assert 0 < (m + 6 * slope) * A - slope * (14 * D + A - D) < q.P
    beta = F(P - slope * gap, den)
    net = gap * (m * old.A + slope * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)
    values = []
    for g in range(7 + ceil(F(m, slope))):
        order = m + (6 - g) * slope
        large = (order, W, L, None, H, U, K, mix)
        small = (order - g, W - 4, L - 1, None, H - h, U - 2, K - 1, mix - 3)
        R, S = old.local(*large), old.local(*small)
        assert R >= S >= 0
        if independent:
            assert R == audit.alt.local(*large)
            assert S == audit.alt.local(*small)
        if order <= 0:
            assert R == S == 0
        values.append(F(net - n * (R - S), den))
    assert m + (6 - (len(values) - 1)) * slope <= 0
    if slope == 42100:
        assert min(values[:4]) >= 873000 + 15000000
        assert min(values[4:7]) >= 873000
        assert min(values[7:]) >= -803500
        assert n * beta >= 5900000
    else:
        assert slope == 39000
        assert min(values[:4]) >= 1548800 + 19448000
        assert min(values[4:7]) >= 1548800
        assert values[7] >= -1429500
        assert min(values[8:]) >= -2764500
        assert n * beta >= 8830000
    print(
        "contact",
        slope,
        h,
        "orders",
        len(values),
        "6/7/high floors",
        values[6] // 1,
        values[7] // 1,
        min(values[8:]) // 1,
        "n beta",
        n * beta // 1,
        flush=True,
    )


def geometry():
    E, o = 20000000, 25000000
    assert 500 * GAIN < E and n * GAIN < 1700000 * o
    assert n == 4 * D + 4 and E + o < D
    assert 7 * D + E < 2 * (n - o) and 3 * D + E + o < n - o
    assert A - o > D + E + o and n - o - E - o >= k
    # The weak comparison forces b > 1.99D + 3E + 2a.
    jump = 1676500
    assert n * (873000 - GAIN) > F(199, 100) * D * jump
    assert 5900000 >= 3 * jump and 15000000 >= 2 * jump
    # If c<=E+a, the new comparison forces b>2(D+E+a).
    jump, penalty = 2978300, 1335000
    assert n * (1548800 - GAIN) > 2 * D * jump
    assert 8830000 - penalty >= 2 * jump
    assert 19448000 - penalty >= 2 * jump
    b0 = F(199, 100) * D
    assert 4 * D * (6 * (n - o) + b0 - o) > 3 * (8 * D + E) * n
    assert 8 * D * (16 * (n - o) + 3 * (b0 - o)) > 15 * 9 * D * n
    assert 8 * D * 9 > 15 * n  # coefficient of E after using b>b0+3E
    assert F(5, 8) * 3800000 > F(10000 * D, contact.M + 5 * contact.I) + GAIN
    print("weak forcing, conditional high forcing, and geometric budgets passed", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("--only", choices=("uniform", "signed", "coverage", "contact", "audit"))
    args = ap.parse_args()
    with configured():
        if args.only in (None, "uniform"):
            prior.uniform()
        if args.only in (None, "signed"):
            orders = sum(
                q.check_row(j, *row, A=A, joint=r.JOINT)
                for j, row in enumerate(r.ROWS)
                if j not in (2, 5, 6)
            )
            assert orders == 390
            print("signed orders", orders, flush=True)
        if args.only in (None, "contact", "audit"):
            eighth_certificates()
            geometry()
            for h in (171, 214):
                if args.only != "audit":
                    contact.critical(contact.I, h)
                for slope in (42100, 39000):
                    profile(h, slope, independent=args.only == "audit")
        if args.only in (None, "coverage"):
            total, shape = r.coverage()
            bill = total + n + 214 * k
            assert bill <= q.B
            print("full bill", bill, "shape", shape, "spare", q.B - bill, flush=True)
        if args.only == "audit":
            prior.uniform(independent=True)
            prior.low_degree_audit()
            with patch.object(audit, "exceptional_other", prior.exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
