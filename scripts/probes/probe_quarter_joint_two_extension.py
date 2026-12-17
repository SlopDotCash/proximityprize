#!/usr/bin/env python3
"""Exact replay for quarter-joint-two-extension.md; MCA geometry remains written.

The joint-degree-two factor receives its own enlarged finite source. Two signed
profiles cover different parts of the index-five interval. No local contact
claim for the joint-degree-two coefficient R is assumed.
"""

import argparse
from contextlib import contextmanager
from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

if __package__:
    from . import probe_quarter_eighth_contact as prior
else:
    import probe_quarter_eighth_contact as prior

if not __debug__:
    raise SystemExit("Run without -O or -OO")
p, contact, audit = prior.prior, prior.contact, prior.audit
r, old, q = prior.r, prior.old, prior.q
n, D, k = prior.n, prior.D, prior.k
GAIN = 50000
A = old.A - GAIN
BASE_PARAMETERS = p.parameters
TWO = (1000000, 125000000000, 1765000, 855000, 251000, 485000, 355000, 855000, 45660)


def parameters():
    uni, rows = BASE_PARAMETERS()
    uni, rows = list(uni), list(rows)
    name, m, w, ell, h, u, cuts = uni[4]
    assert (216, 9, 4, 9) in cuts
    cuts = [(217, 9, 4, 9) if c == (216, 9, 4, 9) else c for c in cuts]
    uni[4] = (name, m, w, ell, h, u, cuts)
    rows[0] = (*rows[0][:6], 8, *rows[0][7:12], 4020, 4)
    rows[1] = (*rows[1][:-2], 3928, 4)
    rows[7] = (4, 11, 11, 171, 214, 11, 14, 855000, 251000, 125000000000, 485000, 1765000, 45660, 6)
    rows.append(
        (5, 2, 7, 2, 625, 8, 9 + F(40000000, D), 70000, 20500, 100000000, 70000, 180500, 3990, 4)
    )
    return tuple(uni), rows


def fees():
    uniform = {name: (h, (m * A - 1) // D, w) for name, m, w, ell, h, u, cuts in r.UNIFORM}
    result = {
        name: ceil(4 * k**3 * q.mix(q.g2, q.g2, uniform[name], agreements=A))
        for name in ("Short", "Tall")
    }
    for j, row in enumerate(r.ROWS):
        if j in (5, 6, 7):
            # Regularity ensures actual third-jet degree one also for joint degree two.
            result[j] = r.cleared_fee()
        else:
            w, dl, du, hl, hu, lo, hi, W, L, H, U, V, i, b = row
            shape = (hu, max(du, w + 3), w)
            result[j] = ceil(4 * k**3 * q.mix(shape, shape, (H, V, W), agreements=A))
    assert r.prefix((0, 0, 0)) + max(result.values()) < q.B
    return result


@contextmanager
def configured():
    with patch.multiple(
        p,
        GAIN=GAIN,
        A=A,
        PRIMARY_HEIGHT=2164,
        EXTENSION=40000000,
        EDGE=9 + F(40000000, D),
        parameters=parameters,
    ):
        with p.configured():
            with patch.multiple(
                r, W=855000, L=251000, V=1769000, JOINT={**r.JOINT, 7: (355000, 2)}, final_fees=fees
            ):
                # prior.profile checks a strict cutoff using its own A.
                with patch.multiple(prior, A=A, GAIN=GAIN):
                    yield


def joint_two(h, independent=False):
    m, H, V, W, L, U, K, M, i = TWO
    caps = (W, L, V, H, U, K, M)
    sub = (W - 4, L - 1, V - 11, H - h, U - 2, K - 2, M - 4)
    N, J = old.sizes(*caps)
    P, Q = old.sizes(*sub)
    if independent:
        assert (N, J) == audit.alt.sizes(*caps)
        assert (P, Q) == audit.alt.sizes(*sub)
    gap = N - P
    den = (m + 5 * i) * gap
    assert gap > 0 and P > i * gap
    assert H - 214 > max(V, m + 6 * i + W)
    assert 0 < (m + 6 * i) * A - i * (14 * D + A - D) < q.P
    assert 11 * D > D + 3 * A
    beta = F(P - i * gap, den)
    net = gap * (m * old.A + i * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)
    values = []
    for g in range(7 + ceil(F(m, i))):
        order = m + (6 - g) * i
        large = (order, W, L, None, H, U, K, M)
        small = (order - g, W - 4, L - 1, None, H - h, U - 2, K - 2, M - 4)
        R, S = old.local(*large), old.local(*small)
        assert R >= S >= 0
        if independent:
            assert R == audit.alt.local(*large)
            assert S == audit.alt.local(*small)
        if order <= 0:
            assert R == S == 0
        values.append(F(net - n * (R - S), den))
    assert m + (6 - (len(values) - 1)) * i <= 0
    assert min(values) > 52000 > GAIN and beta > 0
    print(
        "joint two",
        h,
        "orders",
        len(values),
        "minimum",
        min(values) // 1,
        "n beta",
        n * beta // 1,
        flush=True,
    )


def geometry():
    E, o = 25000000, 32000000
    assert 500 * GAIN <= E and n * GAIN < 1700000 * o
    assert n == 4 * D + 4 and E + o < D
    assert 7 * D + E < 2 * (n - o) and 3 * D + E + o < n - o
    assert A - o > D + E + o and n - o - E - o >= k
    b0 = F(49, 25) * D
    assert n * (873000 - GAIN) > b0 * 1676500
    assert 5900000 >= 3 * 1676500 and 15000000 >= 2 * 1676500
    jump, penalty = 2978300, 1335000
    assert n * (1548800 - GAIN) > 2 * D * jump
    assert 8830000 - penalty >= 2 * jump and 19448000 - penalty >= 2 * jump
    assert 4 * D * (6 * (n - o) + b0 - o) > 3 * (8 * D + E) * n
    assert 8 * D * (16 * (n - o) + 3 * (b0 - o)) > 15 * 9 * D * n
    assert 8 * D * 9 > 15 * n
    assert F(5, 8) * 3800000 > F(10000 * D, contact.M + 5 * contact.I) + GAIN
    print("joint-one geometry and identity-label inequalities passed", flush=True)


def signed(independent=False):
    original_pop, original_rank = q.popz, q.rankj

    def population(W, L, V, H, U):
        result = original_pop(W, L, V, H, U)
        assert result == audit.alt.sizes(W, L, V, H, U, W, W)
        return result

    def rank(m, W, L, H, U):
        result = original_rank(m, W, L, H, U)
        assert result == audit.alt.local(m, W, L, None, H, U, W, W)
        return result

    with patch.multiple(
        q,
        popz=population if independent else original_pop,
        rankj=rank if independent else original_rank,
    ):
        orders = sum(
            q.check_row(j, *row, A=A, joint=r.JOINT)
            for j, row in enumerate(r.ROWS)
            if j not in (2, 5, 6, 7)
        )
    assert orders == 391
    print("noncritical signed orders", orders, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("--only", choices=("uniform", "signed", "coverage", "contact", "audit"))
    mode = ap.parse_args().only
    with configured():
        if mode in (None, "uniform"):
            p.uniform()
        if mode in (None, "signed", "audit"):
            signed(independent=mode == "audit")
        if mode in (None, "contact", "audit"):
            prior.eighth_certificates()
            geometry()
            for h in (171, 214):
                contact.critical(contact.I, h)
                for slope in (42100, 39000):
                    prior.profile(h, slope, independent=mode == "audit")
                joint_two(h, independent=mode == "audit")
        if mode in (None, "coverage"):
            total, shape = r.coverage()
            bill = total + n + 214 * k
            assert (total, shape) == (154089605680249469409670444379365597883, (233, 23, 3))
            assert bill <= q.B
            print("full bill", bill, "shape", shape, "spare", q.B - bill, flush=True)
        if mode == "audit":
            p.uniform(independent=True)
            p.low_degree_audit()
            with patch.object(audit, "exceptional_other", p.exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
