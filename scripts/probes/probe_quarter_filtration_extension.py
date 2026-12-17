#!/usr/bin/env python3
"""Exact quarter MCA replay using low-degree filtration and two longer cuts.

See quarter-filtration-extension.md. Geometry is written, not certified by
executing this program. All checks are exact and require assertions.
"""

import argparse
from contextlib import contextmanager
from fractions import Fraction as F
from math import ceil, prod
from itertools import product
from unittest.mock import patch

import probe_quarter_contact as contact
import probe_quarter_mca_reserved_checks as audit

if not __debug__:
    raise SystemExit("Run without -O or -OO")
r, old, q = contact.r, contact.old, contact.q
D, n, k = contact.D, contact.n, contact.k
GAIN = 34800
A = old.A - GAIN
PRIMARY_HEIGHT = 2140
EXTENSION = 15000000
EDGE = 9 + F(EXTENSION, D)
MIXED = {0: 49, 1: 58, 2: 112}


def parameters():
    uni = list(old.uniform)
    uni[0] = ("Primary", 67, 52, 14, PRIMARY_HEIGHT, 29, [])
    uni[1] = ("Bridge", 80, 62, 17, 2300, 34, q.trans(1460, 80, 23))
    uni[2] = ("Early", 150, 118, 34, 4070, 65, uni[2][-1])
    cuts = [
        (241, 10, 3, 10),
        (597, 4, 4, 4),
        (502, 5, 4, 5),
        (375, 6, 4, 6),
        (300, 7, 4, 7),
        (251, 8, 4, 8),
        (216, 9, 4, 9),
        (215, 10, 4, 10),
    ]
    uni[4] = ("Short", 60000, 49530, 13440, 840000, 26880, cuts)
    uni[5] = (
        "Tall",
        18300,
        14320,
        4201,
        44500000,
        8402,
        [(2, 2, 5, EDGE), (10, 10, 5, 9), *uni[5][-1][1:]],
    )
    rows = list(old.rows)
    rows[2] = rows[3]
    for idx, slope in ((0, 4016), (1, 3930), (7, 4531)):
        rows[idx] = (*rows[idx][:-2], slope, rows[idx][-1])
    for idx in (0, 1):
        rows[idx] = (*rows[idx][:6], EDGE, *rows[idx][7:])
    rows[5] = rows[6] = (
        4,
        11,
        11,
        171,
        214,
        11,
        14,
        contact.W,
        contact.L,
        contact.H,
        contact.U,
        contact.V,
        contact.I,
        6,
    )
    rows.append((5, 9, 9, 9, 625, 9, EDGE, 70000, 21000, 100000000, 70000, 170000, 3800, 4))
    return tuple(uni), rows


def direct(h, d, w):
    """Written filtration theorem requires a>b>=4, hence d>=5."""
    a = max(h - 1, 3, ceil(F(n - A + 1, k)))
    b = max(d - 1, 2)
    ordinary = ceil(q.vol(a, b, w - 2) * (k + 4) ** 4)
    if w == 4 and a > b >= 4:
        return min(ordinary, q.filtered(a, b, A))
    return ordinary


@contextmanager
def configured():
    uni, rows = parameters()
    aux = tuple(
        (h, (m * A - 1) // D, w)
        for name, m, w, ell, h, u, cs in uni
        if name in ("Bridge", "Early", "Middle")
    )
    with (
        patch.multiple(
            r,
            A=A,
            UNIFORM=uni,
            AUX=aux,
            ROWS=rows,
            ENTRIES=((PRIMARY_HEIGHT, 121, 52), (1460, 80, 23), (625, 36, 11)),
            JOINT={**q.joint, 5: (contact.K, 1), 6: (contact.K, 1)},
            H=contact.H,
            V=1769000,
            W=contact.W,
            L=contact.L,
            direct=direct,
        ),
        patch.multiple(contact, A=A, GAIN=GAIN),
    ):
        r.exceptional.cache_clear()
        r.prefix.cache_clear()
        try:
            yield
        finally:
            r.exceptional.cache_clear()
            r.prefix.cache_clear()


def uniform(independent=False):
    size, local = old.sizes, old.local
    if independent:

        def size(*args):
            x = audit.alt.sizes(*args)
            assert x == old.sizes(*args)
            return x

        def local(*args):
            x = audit.alt.local(*args)
            assert x == old.local(*args)
            return x

    for idx, mix in MIXED.items():
        name, m, w, ell, h, u, corners = r.UNIFORM[idx]
        v = (m * A - 1) // D
        N, J = size(w, ell, v, h, u, w, mix)
        assert N == old.pop(w, ell, v, h, u, mix)
        R = local(m, w, ell, None, h, u, w, mix)
        surplus = m * A * N - D * J - n * R
        losses = [0]
        for x, y, z, t in corners:
            loss = 0
            for j in range(1, min(h // x, w // z, ell, u // 2, mix // 3) + 1):
                vr = min(v - j * y, (m * A - 1 - j * t * D - (j - 1) * (A - D)) // D)
                if vr < 0:
                    break
                count = size(w - j * z, ell - j, vr, h - j * x, u - 2 * j, w - j * z, mix - 3 * j)[
                    0
                ]
                assert count == old.pop(w - j * z, ell - j, vr, h - j * x, u - 2 * j, mix - 3 * j)
                loss += (A - D) * count
            losses.append(loss)
        margin = min(surplus - x for x in losses)
        print(
            "mixed uniform",
            name,
            "NJR",
            N,
            J,
            R,
            "minimum",
            margin,
            "floor",
            margin // (m * N),
            flush=True,
        )
        assert margin > 0
    q.checks(A, [r.UNIFORM[j] for j in (3, 4, 5)])


def exceptional_other():
    """Independent polar expansion, with the actual larger primary height."""
    a, b, w = r.ENTRIES[0]
    c = w + 2
    theta = F(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    p0 = b * (2 * a - b)
    p1 = 3 * c * p0 - 3 * a * c * c + c**3
    p4 = 3 * c * c * p0 - 3 * a * c**3 + F(7 * c**4, 8)
    result = ceil(24 * a + p4 * (4 * k**3 + 2 * b2) + p1 * b2 + p0 * b1)
    assert (result, b2) == r.exceptional()
    return result, b2


def shifted_contact():
    """All endpoint comparisons are homogeneous affine numerators in height."""
    m, slope, V = contact.M, contact.SLOPE, 1769000
    W, L, H, U, K, mix = contact.W, contact.L, contact.H, contact.U, contact.K, contact.MIX
    N, J = old.sizes(W, L, V, H, U, K, mix)
    assert (N, J) == contact.sizes(W, L, V, H, U, K, mix, None, key=103)
    for h in (171, 214):
        P, Q = old.sizes(W - 4, L - 1, V - 11, H - h, U - 2, K - 1, mix - 3)
        assert (P, Q) == contact.sizes(
            W - 4, L - 1, V - 11, H - h, U - 2, K - 1, mix - 3, None, key=103
        )
        gap = N - P
        den = (m + 5 * slope) * gap
        assert H - 214 > max(V, m + 6 * slope + W)
        assert 0 < (m + 6 * slope) * A - slope * (14 * D + A - D) < q.P
        beta = F(P - slope * gap, den)
        assert beta > 0
        net = gap * (m * old.A + slope * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)
        values = []
        for g in range(7 + ceil(F(m, slope))):
            order = m + (6 - g) * slope
            R = old.local(order, W, L, None, H, U, K, mix)
            S = old.local(order - g, W - 4, L - 1, None, H - h, U - 2, K - 1, mix - 3)
            assert R >= S >= 0
            if g in (6, 7):
                assert R == contact.rank(order, W, L, None, H, U, K, mix, None, key=103)
                assert S == contact.rank(
                    order - g, W - 4, L - 1, None, H - h, U - 2, K - 1, mix - 3, None, key=103
                )
            if order <= 0:
                assert R == S == 0
            values.append(F(net - n * (R - S), den))
        mid, high = values[6], values[7]
        jump = mid - high
        assert jump > 0
        assert all(x >= mid for x in values[4:7])
        assert all(x >= high for x in values[7:])
        assert all(x - mid >= 2 * jump for x in values[:4])
        assert n * beta >= 2 * jump
        assert n * (mid - GAIN) > 2 * D * jump
        print(
            "shift endpoint",
            h,
            "mid/high",
            mid // 1,
            high // 1,
            "symmetric floor",
            (mid + high) // 2,
            "forcing margin",
            n * (mid - GAIN) - 2 * D * jump,
            flush=True,
        )


def geometry():
    E, o = 18000000, 23000000
    assert 500 * GAIN < E and n * GAIN < 1700000 * o
    assert n == 4 * D + 4 and E + o < D
    assert 7 * D + E < 2 * (n - o) and 3 * D + E < n - o
    assert A - o > D + E + o and n - o - E - o >= k
    assert 4 * D * (6 * (n - o) + 2 * D - o) > 3 * (8 * D + E) * n
    assert 8 * D * (16 * (n - o) + 6 * D - 3 * o) > 15 * (9 * D + E) * n
    assert F(5, 8) * 3800000 > F(10000 * D, contact.M + 5 * contact.I) + GAIN
    print("geometric bounds", E, o, "passed", flush=True)


def low_degree_audit():
    """Re-enumerate transverse selections, including the newly used b=4,5,6."""
    checks = 0
    for b in range(4, 11):
        for a in range(b + 1, 640):
            z = 0
            for choices in product(range(3), repeat=4):
                rplus = choices.count(2)
                if choices.count(0) > 1 or rplus < 2:
                    continue
                ways = prod(
                    (a - b, (b - 1, b - 3, b - 2, b - 2)[i], (1, 2, 1, 1)[i])[j]
                    for i, j in enumerate(choices)
                )
                z += ways * (2 ** (rplus - 1) - 1) * (1 if choices[0] == 2 else 2)
            assert z == (28 * b - 23) * a - 14 * b * b + 11 > 0
            volume = 24 * a * b - 12 * b * b - 24 * a + 14
            independent = ceil(volume * (k + 4) ** 4 - F(z * (k - 1) ** 4, 6))
            assert independent == q.filtered(a, b, A)
            assert (k + 4 - ceil(F(k - 1, 3))) * a >= n - A + 1
            checks += 1
    print("low-degree transverse and filtered-price checks", checks, flush=True)


def failed_lower_slope():
    """Counterprofile to a numerical forcing claim, not an MCA construction."""
    counts = (536870914, 530730634, 6140276)
    assert sum(counts) == n and counts[1] + counts[2] == 2 * D
    N, J = old.sizes(contact.W, contact.L, contact.V, contact.H, contact.U, contact.K, contact.MIX)
    P, Q = old.sizes(
        contact.W - 4,
        contact.L - 1,
        contact.V - 11,
        contact.H - 171,
        contact.U - 2,
        contact.K - 1,
        contact.MIX - 3,
    )
    gap = N - P
    for slope in (contact.I, 39000):
        den = (contact.M + 5 * slope) * gap
        net = gap * (contact.M * old.A + slope * (5 * old.A - 10 * D)) + 11 * D * P - D * (J - Q)
        values = []
        for g in (6, 7, 8):
            order = contact.M + (6 - g) * slope
            cost = old.local(
                order, contact.W, contact.L, None, contact.H, contact.U, contact.K, contact.MIX
            )
            cost -= old.local(
                order - g,
                contact.W - 4,
                contact.L - 1,
                None,
                contact.H - 171,
                contact.U - 2,
                contact.K - 1,
                contact.MIX - 3,
            )
            values.append(F(net - n * cost, den))
        assert sum(x * y for x, y in zip(counts, values)) <= 50000 * n
    marked = (446362408, 39230794, 0)
    a = old.A - 50000
    assert sum(marked) == a and all(x <= y for x, y in zip(marked, counts))
    contact_sum = sum(x * g for x, g in zip(marked, (6, 7, 8)))
    assert contact_sum == 11 * D + 1 <= 11 * D + a - D
    print("failed lower-slope counterprofile", counts, "marked support", marked, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("--only", choices=("uniform", "signed", "coverage", "audit", "contact"))
    args = ap.parse_args()
    with configured():
        if args.only in (None, "uniform"):
            uniform()
        if args.only in (None, "signed"):
            orders = sum(
                q.check_row(j, *row, A=A, joint=r.JOINT)
                for j, row in enumerate(r.ROWS)
                if j not in (2, 5, 6)
            )
            print("signed orders", orders, flush=True)
        if args.only in (None, "contact"):
            contact.local()
            geometry()
            for h in (171, 214):
                contact.critical(contact.I, h)
            shifted_contact()
        if args.only in (None, "coverage"):
            total, shape = r.coverage()
            bill = total + n + 214 * k
            assert bill <= q.B
            print(
                "including identity labels", bill, "shape", shape, "spare", q.B - bill, flush=True
            )
        if args.only == "audit":
            uniform(independent=True)
            low_degree_audit()
            failed_lower_slope()
            with patch.object(audit, "exceptional_other", exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
