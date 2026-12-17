#!/usr/bin/env python3
"""A degree-nine interpolation interval and a higher fourth-index cutoff.

Exact replay for quarter-ninth-band.md, with the weighted contact
argument of quarter-contact-discriminant.md.
"""

import argparse
from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

if not __debug__:
    raise SystemExit("Run without -O or -OO to keep verification enabled.")

import probe_quarter_contact as c
from probe_quarter_contact import D, H, I, K, L, M, U, V, W, k, n, old, q, r

A = 485610202
GAIN = old.A - A
ENTRIES = ((2140, 121, 52), (1460, 80, 23), (625, 36, 11))
LOW, HIGH = 171, 215
CUT = F(181, 20)


def parameters():
    uniform = list(old.uniform)
    uniform[0] = ("Primary", 67, 52, 14, 2140, 28, [])
    uniform[1] = ("Bridge", 80, 62, 17, 2300, 34, q.trans(*ENTRIES[1]))
    uniform[2] = ("Early", 150, 118, 34, 4070, 65, q.trans(*ENTRIES[2]))
    short = [*uniform[4][-1][:-1], (HIGH + 1, 9, 4, 9)]
    uniform[4] = ("Short", 260000, 214500, 58240, 3640000, 116480, short)
    tall = [(2, 2, 5, CUT), *uniform[5][-1][1:]]
    uniform[5] = ("Tall", 18300, 14320, 4201, 41500000, 8402, tall)
    # IDs 0,1 and the new index-five degree-nine row cover all integers
    # below the Tall cutoff independent of which way CUT*D rounds.
    hi = F(ceil(CUT * D) - 1, D)
    assert hi * D + 1 == ceil(CUT * D) and 9 <= hi < 10
    rows = [(*t[:4], HIGH if t[4] == 214 else t[4], *t[5:]) for t in old.rows]
    for j, i in ((0, 4016), (1, 3930)):
        z = rows[j]
        rows[j] = (*z[:6], hi, *z[7:12], i, z[13])
    rows[2] = (5, 9, 9, 9, 625, 9, hi, *rows[1][7:12], 3762, 4)
    rows[7] = (*rows[7][:12], 4531, 6)
    rows[5] = rows[6] = (4, 11, 11, LOW, HIGH, 11, 14, W, L, H, U, V, I, 6)
    return uniform, rows


def audit_prefix():
    import probe_quarter_mca_reserved_checks as other

    def primary():
        h, d, w = ENTRIES[0]
        z = w + 2
        a = F(k * n, A)
        b1 = 2 * a + 1
        b2 = 3 * a * a + b1
        p0 = d * (2 * h - d)
        p1 = 3 * z * (p0 - h * z) + z**3
        p4 = 3 * z * z * p0 - 3 * h * z**3 + F(7 * z**4, 8)
        out = ceil(24 * h + p4 * (4 * k**3 + 2 * b2) + p1 * b2 + p0 * b1)
        assert (out, b2) == r.exceptional()
        return out, b2

    with patch.object(other, "exceptional_other", primary):
        other.accounting()
        other.cleared_degree()


def inherited(audit=False):
    uni, rows = parameters()
    aux = tuple(
        (h, (m * A - 1) // D, w)
        for name, m, w, l, h, u, t in uni
        if name in ("Bridge", "Early", "Middle")
    )
    joint = {**q.joint, 5: (K, 1), 6: (K, 1)}
    with patch.multiple(
        r,
        HI=HIGH,
        A=A,
        UNIFORM=tuple(uni),
        AUX=aux,
        ENTRIES=ENTRIES,
        ROWS=rows,
        JOINT=joint,
        H=H,
        V=V,
        W=W,
        L=L,
    ):
        r.exceptional.cache_clear()
        r.prefix.cache_clear()
        try:
            assert ENTRIES[0] == (uni[0][4], (67 * A - 1) // D, uni[0][2])
            assert ENTRIES[2] == q.g2 and aux == (
                (2300, 144, 62),
                (4070, 271, 118),
                (180000, 2713, 1170),
            )
            assert all(x <= y for x, y in zip(ENTRIES[0], aux[0], strict=True))
            assert uni[0][3] <= uni[1][3] and uni[0][5] <= uni[1][5]
            if audit:
                audit_prefix()
                return
            r.uniform_checks()
            count = sum(
                q.check_row(j, *row, A=A, joint=joint)
                for j, row in enumerate(rows)
                if j not in (5, 6)
            )
            assert count == 390
            best = r.coverage()
            assert best == (154092516827192147406160516429166596778, (420, 13, 3))
            total = best[0] + k * HIGH + n
            assert total <= q.B
            print("orders", count, "joint total", total, "spare", q.B - total, flush=True)
        finally:
            r.prefix.cache_clear()
            r.exceptional.cache_clear()


def critical():
    # Move the agreement reference up by ten in Base. Every T increases
    # by exactly ten. The original strict positivity check then certifies
    # a lower bound of -10, charged in both Base inequalities below.
    with patch.multiple(c, A=A, GAIN=GAIN, HIGH=HIGH):
        c.local()
        c.arithmetic()
        assert 500 * (GAIN + 10) < 17000000 and n * (GAIN + 10) < 1700000 * 21000000
        assert F(5, 8) * 3800000 > F(c.DISCOUNT * D, M + 5 * I) + GAIN + 10
        for h in (LOW, HIGH):
            with patch.object(old, "A", old.A + 10):
                c.critical(I, h)
            c.critical(c.SLOPE, h)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=("critical", "inherited", "audit"))
    arg = parser.parse_args()
    if arg.only in (None, "critical"):
        critical()
    if arg.only in (None, "inherited"):
        inherited()
    if arg.only == "audit":
        inherited(audit=True)
    if not arg.only:
        print("PASS", A, n - A, n - A + 1)
