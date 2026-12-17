"""Exact cofactor, moment and population checks for half-tilted-trace.md."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: half_tilted_trace.py")

import json
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import (
        higher_7224,
        signed_7225,
    )
    from . import higher_weights as hh
    from . import nine_ranges as nr
    from . import primary_7224 as ref
    from . import separant_ladder as ladder
else:
    import higher_7224
    import higher_weights as hh
    import nine_ranges as nr
    import primary_7224 as ref
    import separant_ladder as ladder
    import signed_7225

pr = ref.pr
N, D, K, R = 2**30, 2**29 - 1, 2**29, ref.REMAINING
assert R == 146759943553630590310599705471681762236
assert (pr.D, pr.N, pr.K) == (D, N, K) and pr.ep.GRAPH == F(8, 3) * (K + 80) ** 3
Z = (480000, 355147, 645868, 66492, 2256774)
Y = (480000, 353737, 645868, 66269, 2261364)


@cache
def source(sp):
    m, W, v, c, h = sp
    assert m * N + 5 < pr.B and 4 * c <= W <= v < K - 2600 and h >= 3 * v
    z, _p, _u, _r, cost = pr.prior.source(sp)
    return z, cost


A = 722375000
G = A - D + 4
V = F(1, 10000)


def mass(d, w, grade, spec, L, eta):
    _m, W, v, c, h = spec
    b, i, j, a, r, step = (pr.hl.LinearForm(t + (0,)) for t in pr.hl.I)
    x = i + j + a + r
    t = b + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // 2))]
    cuts = [
        t + d * step - v,
        i + 2 * j + 3 * a + 4 * r + w * step - W,
        r + 2 * step - c,
        3 * t + 2 * x + grade * step - h,
        3 * t + (3 * d + 1) * step - (3 * (L + W + eta) // D),
    ]
    assert 3 * eta >= D
    mass = pr.hl.count(box, cuts)
    assert mass == pr.hl.count(box, cuts, k=100003)
    return mass


@cache
def support(spec):
    m, W, _v, c, _h = spec
    z, cost = source(spec)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = nr.wc.h.tc.count(box, [nr.weight - W])
    ell = round(F(7 * z, 9 * P))
    assert ell * A < m * N and ell + m < pr.B and V <= F(1, 1000)
    L = (m - 1) * A + int(N * ell * V)
    debit = P * N * (9 * ell**2 * V / 14 + F(ell, 10))
    print("weighted", spec, "P ell cutoff", P, ell, L, flush=True)
    return z, cost, L, debit


def test(d, w, grade, spec, U, trace):
    m, W, v, _c, h = spec
    z, cost, L, debit = support(spec)
    low = (m * A * z - cost - 1) // mass(d, w, grade, spec, m * A, G - U) - (G - U)
    hi = (L * z - cost - debit - 1) // mass(d, w, grade, spec, L, G) - G
    reg = ceil(pr.ep.GRAPH * pr.ep.phi(d, w, v, W))
    E, B = d - 1, w - 3
    a = (d * B**4 + 4 * w * E * B**3 - F(25, 12) * w * B**4) / 24
    b = (
        d * (B - 1) * B**3
        + w * E * B**3
        + 3 * w * (B - 1) * E * B**2
        - F(25, 12) * w * (B - 1) * B**3
    ) / 24
    hank = ceil((a + b) * (K + 4) ** 3 * (12 * U + 70)) if w == 11 else 0
    print(
        "row",
        d,
        w,
        grade,
        U,
        "margins",
        low,
        hi,
        "regular",
        reg,
        "hankel",
        hank,
        "sum",
        reg + hank,
        flush=True,
    )
    assert low > 0 and hi > 0 and max(reg + hank, 2 * reg + 27) < R
    assert (2, w, d) in ref.rs.TERMINAL
    assert a + b == ladder.ladder(d, w, 2)
    assert reg + trace < R
    assert ceil(pr.ep.GRAPH * pr.ep.phi(d, w, 4 * nr.v, 4 * nr.W)) + 27 < R
    assert U < A - D and 12 * U + 40 < K and max(32 * U + 200, 31275506287 + 4) < pr.B
    for j in (2, 3, 4):
        h = min(j, 3) * U
        size = 2 * h
        assert size * (size - 1 + j + 32) <= (12 * U + 70) * (size - h)
    assert 6 * A >= N and 10 * (A - K) >= N
    return max(
        reg + hank,
        reg + trace,
        2 * reg + 27,
        ceil(pr.ep.GRAPH * pr.ep.phi(d, w, 4 * nr.v, 4 * nr.W)) + 27,
    )


def trace_bound():
    alpha = F(A, N)
    for q0 in range(6, 53):
        s = F(73 * q0, 100)
        assert (2 * s - 1) / alpha > 2 * (q0 - 1)
        assert (2 * s - 1) * (
            q0 * D - 3600000 - F(N * q0, 200)
        ) / alpha - N * s * s > q0 * (q0 - 1) * D
    print("ordinate degree at most 5")
    caps = [0] * 3
    for i, j, k, t in product(range(12), range(6), range(4), range(3)):
        w = i + 2 * j + 3 * k + 4 * t
        if w < 11 or w == 11 and i + j + k + t >= 6:
            caps[t] = max(caps[t], 2 * i + 5 * j + 8 * k)
            if t == 2:
                assert k == 0
    assert caps == [27, 16, 5] and caps[0] + caps[2] == 2 * caps[1]
    L = K + 4
    E = 30 + F(1, L)
    Gt = 8
    vol = 2 * F(Gt**3, 2 * 5 * 8) * (4 * E - Gt * (F(1, 2) + F(1, 5) + F(1, 8)))
    trace = ceil(vol * L**4)
    print("tilted caps, normalized degree, trace charge", caps, vol, trace)
    assert trace == 120587567379319876229106044239889152082
    return trace


def short_moments():
    bank = {}
    for mod in [nr, signed_7225, higher_7224]:
        bank.update(
            {
                (r, tuple(p)): co
                for r, p, co in json.loads(
                    Path(mod.__file__).with_suffix(".json").read_text()
                )["moment"]
            }
        )
    for w in (11, 12):
        hh.bands(w)
    count = states = 0
    best = 10**12
    for d in range(22, 28):
        for r in range(3, 8 if d <= 23 else (5 if d == 27 else 6)):
            for part in nr.parts(d - r):
                ss = nr.data(r, part)
                co = bank.get((r, part)) or nr.default(part, ss)
                B, Q, c = nr.row(r, part, co, ss)
                gap = (B - 3 - nr.N * Q * V - 1800000) // 1
                assert gap > 0, (d, r, part, gap)
                best = min(best, gap)
                count += 1
                states += c
            print(
                "retained degree, length, cumulative partitions, states, minimum margin",
                d,
                r,
                count,
                states,
                best,
                flush=True,
            )

    assert (count, states, best) == (1312, 689901, 14385057)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    totals = []
    trace = trace_bound()
    for w, d, grade, sp in [(11, 27, 91, Z), (12, 22, 82, Y), (12, 23, 82, Y)]:
        m = sp[0]
        z, cost = source(sp)
        margin = (m * A * z - cost - 1) // mass(d, w, grade, sp, m * A, G) - G
        print("extra grade row", w, d, grade, margin, flush=True)
        assert margin > 0
    for w, d, e, sp, U in [
        (11, 26, 12, Z, 1650000),
        (11, 27, 0, Z, 1400000),
        (11, 24, 22, Z, 1400000),
        (11, 25, 18, Z, 1400000),
        (12, 22, 8, Y, 1800000),
        (12, 23, 0, Y, 1800000),
    ]:
        totals.append(test(d, w, 3 * d + e, sp, U, trace))
    for w, d, s in [(11, 28, Z), (12, 24, Y)]:
        sp = s
        m, W, v, _c, _h = sp
        z, cost = source(sp)
        margin = (m * A * z - cost - 1) // mass(d, w, 3 * d, sp, m * A, G) - G
        charge = max(
            ceil(pr.ep.GRAPH * pr.ep.phi(dd, ww, v, W))
            for qq, ww, dd in ref.rs.TERMINAL
            if qq == 2 and ww >= w and dd >= d
        )
        print(w, d, margin, charge, flush=True)
        assert margin > 0 and charge < R

    assert max(totals) == 141080134684024091860129832592006243328
    assert R - max(totals) == 5679808869606498450469872879675518908
    with patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS):
        short_moments()
    return max(totals)


if __name__ == "__main__":
    verify()
