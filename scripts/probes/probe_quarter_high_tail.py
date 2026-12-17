#!/usr/bin/env python3
"""Exact replay for quarter-high-tail.md. The geometry is a written proof."""

import argparse
from contextlib import contextmanager
from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

if __package__:
    from . import probe_quarter_joint_two_extension as previous
else:
    import probe_quarter_joint_two_extension as previous

if not __debug__:
    raise SystemExit("Run with assertions enabled")
p, contact, audit = previous.p, previous.contact, previous.audit
r, old, q = previous.r, previous.old, previous.q
n, D, k = previous.n, previous.D, previous.k
GAIN = 70000
A = old.A - GAIN
EDGE = 9 + F(60000000, D)
BASE = (853600, 246000, 1765000, 492000, 405000, 831400, 46230, 1)
TILT = (853600, 246000, 1769000, 492000, 405000, 831400, 37500, 1)
TWO = (854000, 243000, 1765000, 489000, 345000, 854000, 45441, 2)


def parameters():
    uni, rows = previous.parameters()
    uni = list(uni)
    uni[1] = ("Bridge", 80, 62, 17, 2315, 34, q.trans(1470, 80, 23))
    uni[2] = ("Early", 150, 119, 34, 4080, 68, q.trans(625, 36, 11))
    cuts = [*uni[4][-1][:-2], (219, 9, 4, 9), (215, 9, 4, 10)]
    uni[4] = (*uni[4][:-1], cuts)
    uni[5] = (*uni[5][:-1], [(2, 2, 5, EDGE), (10, 10, 5, 10), *uni[5][-1][2:]])
    rows[0] = (5, 2, 7, 2, 625, 4, 8, 70000, 20500, 100000000, 70000, 180900, 4033, 4)
    rows[1] = (
        5,
        8,
        8,
        8,
        625,
        8,
        EDGE,
        70000,
        20500,
        100000000,
        70000,
        174950,
        3915,
        4,
    )
    rows[7] = (
        4,
        11,
        11,
        171,
        214,
        11,
        14,
        TWO[0],
        TWO[1],
        contact.H,
        TWO[3],
        TWO[2],
        TWO[6],
        6,
    )
    for j in (10, 11):
        rows[j] = (*rows[j][:6], EDGE, *rows[j][7:])
    # The degree-nine sliver is strictly below the old 11D endpoint.
    rows.append((4, 9, 9, 217, 218, 9, 10, *rows[3][7:]))
    return tuple(uni), rows


@contextmanager
def configured():
    with (
        patch.multiple(p, GAIN=GAIN, A=A, PRIMARY_HEIGHT=2198, parameters=parameters),
        p.configured(),
        patch.object(previous, "A", A),
        patch.multiple(
            r,
            ENTRIES=((2198, 121, 52), (1470, 80, 23), (625, 36, 11)),
            JOINT={**r.JOINT, 7: (TWO[4], 2)},
            W=855000,
            L=251000,
            V=1769000,
            final_fees=previous.fees,
        ),
    ):
        assert r.UNIFORM[0][4] == r.ENTRIES[0][0]
        for j in (1, 2):
            assert r.UNIFORM[j][-1] == q.trans(*r.ENTRIES[j])
        yield


def rank_profile(h, data, independent, agreements):
    """At fixed contact order, all numerators are affine in the height."""
    W, L, V, U, K, M, i, degree = data
    m, H = contact.M, contact.H
    assert (m, H) == (1000000, 125000000000)
    assert W <= r.W and L <= r.L and V <= r.V and H == r.H
    assert H - 214 > max(V, m + 6 * i + W)
    assert (
        0
        < (m + 6 * i - 10000) * agreements - i * (13 * D + agreements)
        < (m + 6 * i) * agreements
        < q.P
    )
    assert 11 * D > D + 3 * agreements
    caps = W, L, V, H, U, K, M
    sub = W - 4, L - 1, V - 11, H - h, U - 2, K - degree, M - (2 + degree)
    N, J = old.sizes(*caps)
    P, Q = old.sizes(*sub)
    if independent:
        assert (N, J) == audit.alt.sizes(*caps)
        assert (P, Q) == audit.alt.sizes(*sub)
    gap = N - P
    den = (m + 5 * i) * gap
    assert P > i * gap > 0
    beta = F(P - i * gap, den)
    net = gap * (m * old.A + i * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)

    def value(g, discount=0):
        order = m + (6 - g) * i - discount
        large = (order, W, L, None, H, U, K, M)
        small = (order - g, *sub[:2], None, *sub[3:])
        R, S = old.local(*large), old.local(*small)
        assert R >= S >= 0
        if independent:
            assert R == audit.alt.local(*large) and S == audit.alt.local(*small)
        if order <= 0:
            assert R == S == 0
        if discount:
            assert order > g
        return F(net - n * (R - S), den)

    values = [value(g) for g in range(7 + ceil(F(m, i)))]
    assert m + (7 - len(values)) * i <= 0
    return values, beta, value


def profile(h, data, independent):
    values, beta, value = rank_profile(h, data, independent, A)
    i = data[6]
    if data == BASE:
        assert min(values) > 0 and beta >= F(1, 500)
        assert min(values[:6] + values[8:]) > 1700000
        assert min(value(g, 10000) - values[g] for g in (6, 7)) > 3800000
    elif data == TILT:
        assert min(values[:4]) >= 1882000 + 5300000 + 14000000
        assert min(values[4:6]) >= 1882000 + 5300000
        assert values[6] >= 1882000
        assert values[7] >= -1740000
        assert min(values[8:]) >= -4212000
        assert n * beta >= 10240000
    else:
        assert data == TWO and min(values) > GAIN
    print(
        "profile",
        i,
        h,
        "orders",
        len(values),
        "floors",
        [
            min(g) // 1
            for g in (values[:4], values[4:6], [values[6]], [values[7]], values[8:])
        ],
        "n beta",
        n * beta // 1,
        flush=True,
    )


def geometry():
    E, o = 35000000, 45000000
    assert GAIN <= 70000 and 500 * GAIN <= E and n * GAIN < 1700000 * o
    assert n == 4 * D + 4 and E + o < D
    assert 7 * D + E < 2 * (n - o) and 3 * D + E + o < n - o
    assert A - o > D + E + o and n - o - E - o >= k
    jump, penalty = 3622000, 2472000
    b0 = F(37, 20) * D
    assert n * (1882000 - GAIN) > b0 * jump + penalty * o
    assert 5300000 + penalty > 2 * jump and 10240000 > F(27, 10) * jump
    assert n * (1882000 - GAIN) > 2 * D * jump
    assert min(10240000, 14000000) - penalty > 2 * jump
    for u in (0, o):
        for e in (0, E):
            b = b0 + F(27, 10) * e + 2 * u
            assert 4 * D * (6 * (n - u) + b) > 3 * (8 * D + e) * n
            assert 8 * D * (16 * (n - u) + 3 * b) > 15 * (9 * D + e) * n
    net = F(5, 8) * 3800000 - F(10000 * D, contact.M + 5 * contact.I)
    assert net - F(2100000 * o, n) > GAIN
    print(
        "net floor after paying the high tail",
        (net - F(2100000 * o, n)) // 1,
        flush=True,
    )


def signed(independent, agreements=A, expected=565):
    pop, rank = q.popz, q.rankj

    def check_pop(W, L, V, H, U):
        result = pop(W, L, V, H, U)
        assert result == audit.alt.sizes(W, L, V, H, U, W, W)
        return result

    def check_rank(t, W, L, H, U):
        result = rank(t, W, L, H, U)
        assert result == audit.alt.local(t, W, L, None, H, U, W, W)
        return result

    with patch.multiple(
        q,
        popz=check_pop if independent else pop,
        rankj=check_rank if independent else rank,
    ):
        count = sum(
            q.check_row(j, *row, A=agreements, joint=r.JOINT)
            for j, row in enumerate(r.ROWS)
            if j not in (2, 5, 6, 7)
        )
    assert count == expected
    print("noncritical signed orders", count, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument(
        "--only", choices=("uniform", "signed", "coverage", "contact", "audit")
    )
    mode = ap.parse_args().only
    extra = mode == "audit"
    with configured():
        if mode in (None, "uniform", "audit"):
            p.uniform(independent=extra)
        if mode in (None, "signed", "audit"):
            signed(extra)
        if mode in (None, "contact", "audit"):
            contact.local()
            previous.prior.eighth_certificates()
            geometry()
            for h in (171, 214):
                for data in (BASE, TILT, TWO):
                    profile(h, data, extra)
        if mode in (None, "coverage", "audit"):
            largest, triple = r.coverage()
            assert (largest, triple) == (
                154079295661146410198550423276220002270,
                (188, 29, 3),
            )
            bill = largest + n + 214 * k
            assert bill < q.B
            print("including identity labels", bill, "spare", q.B - bill, flush=True)
        if extra:
            p.low_degree_audit()
            with patch.object(audit, "exceptional_other", p.exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
