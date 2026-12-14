"""Charge the primary exceptional locus using degree and derivative weight.

Recompute the ranks at both supports and test the improved sixteenth-rate
profile. See graded-primary.md for the geometric argument.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_primary.py")


import json
from fractions import Fraction as Q
from math import ceil, comb, factorial

if __package__:
    from . import coupled_incidence as ci
else:
    import coupled_incidence as ci


def vol(j, d, w):
    h = sum((Q(1, i) for i in range(1, j + 1)), Q(0))
    return (
        (j + 1) * d * w**j
        - h * w ** (j + 1)
        - sum(
            Q((-1) ** i * comb(j, i), i) * max(0, w - i * d) ** (j + 1)
            for i in range(1, j + 1)
        )
    ) / factorial(j)


def gradient(d, w):
    # Exact first derivatives of V_4, including all chambers.
    a = 5 * w**4 + sum(
        5 * (-1) ** i * comb(4, i) * max(0, w - i * d) ** 4 for i in range(1, 5)
    )
    b = (
        20 * d * w**3
        - Q(125, 12) * w**4
        - sum(
            Q(5 * (-1) ** i * comb(4, i), i) * max(0, w - i * d) ** 4
            for i in range(1, 5)
        )
    )
    assert a >= 0 and b >= 0
    return Q(a, 24), b / 24


def proper_bound(v, W, l):
    V, T = 2 * v // l, 2 * W // l
    best_w = (Q(0), None)
    best_d = (Q(0), None)
    for d in range(1, V + 1):
        for w in range(4, min(T, 4 * d) + 1):
            a, b = gradient(d, w)
            # A coprime compressed equation; an exceptional singular equation.
            choices = [
                (Q(V) * a + Q(T) * b, "compressed"),
                ((d - 1) * a + (w - 4) * b, "singular"),
            ]
            lo, hi = (l + 1) // 2, min(l - 1, v // d, W // w)
            if lo <= hi:
                for r in {lo, hi, min(hi, l - 2)}:
                    if r < lo:
                        continue
                    scale = min(Q(1), Q(2, l - r))
                    da = d - 1 + scale * (v - r * d)
                    wa = w - 4 + scale * (W - r * w)
                    choices.append((da * a + wa * b, ("cofactor", r)))
            z, kind = max(choices, key=lambda t: t[0])
            e = z / 5
            if e / w > best_w[0]:
                best_w = (e / w, (d, w, kind))
            if e / d > best_d[0]:
                best_d = (e / d, (d, w, kind))
    by_w, by_d = T * best_w[0], V * best_d[0]
    return min(by_w, by_d), {
        "weight": [str(by_w), best_w[1]],
        "degree": [str(by_d), best_d[1]],
    }


def evaluate(c, A, e):
    row = c.evaluate(A)
    n = ci.fi.N
    _, W, v, l, b = row["primary"]
    # The old off-factor summand is the original charge with zero auxiliary caps.
    old = ci.fi.hm.tq.base.charge(c.den, A, W, v, l, b, 0, 0)
    B = Q(c.k * n, A)
    V, T = 2 * v // l, 2 * W // l
    small = vol(4, v, W) * (4 * B * B + 2 * B + 1)
    lower = vol(3, V, T) * (8 * B**3 + 4 * B**2 + 2 * B + 1)
    proper = e * (8 * B**3 + 4 * B**2 + 2 * B + 1)
    total = Q(row["total_charge"]) - old + small + lower + proper
    row.update(
        total_charge=str(total),
        total_charge_ceiling=ceil(total),
        primary_parts=[str(x) for x in (small, lower, proper)],
        valid=(
            row["primary_contact_margin"] >= 0
            and row["critical_cut"]["margin"] > 0
            and total < row["budget"]
        ),
    )
    return row


def certify(c):
    assert c.den == 16
    m, W, v, _, b = c.primary
    l = 66
    assert 4 <= l <= m and l**3 <= 108 * (l - 3) ** 2
    assert 10 * (v // l) + b * (W // l) >= 10 + 4 * b
    c.primary = (m, W, v, l, b)
    c.one = (42, 39, 36, 33, 29, 24, 18, 10)
    c.two = (22, 15, 8)
    c.cuts = ci.cuts_for(c.one, c.two)
    e, where = proper_bound(v, W, l)
    assert e == Q(2092712878435, 288)
    row = evaluate(c, 207652670, e)
    prev = evaluate(c, 207652669, e)
    assert (
        row["valid"]
        and row["total_charge_ceiling"] == 152366121390993977203088955364354510590
    )
    assert row["critical_cut"]["margin"] == 217376769846637506286
    assert not prev["valid"] and prev["critical_cut"]["margin"] < 0
    row.update(
        envelope=str(e),
        maxima=where,
        previous_cut=prev["critical_cut"],
        primary_rank=c.first.audit,
        auxiliary_rank=c.board.audit,
    )
    return row


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    with ci.compile_counter(None) as exe:
        print(json.dumps(certify(ci.Certificate(3, exe, 8, 32)), indent=2))
