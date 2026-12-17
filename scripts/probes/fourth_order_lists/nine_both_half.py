"""Weight nine, both last degrees at 723050000. See nine-both-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: nine_both_half.py")


import json
from collections import Counter
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import nine_moment_half as nine
    from . import seventeen_linear as sv
else:
    import nine_moment_half as nine
    import seventeen_linear as sv

wc, h, p, lm = nine.wc, nine.h, nine.p, nine.lm
N, D, M, E = nine.N, nine.D, sv.M, sv.E
A = 723050000
SCHEMES = (
    (3, 13, 45000000, Q(45550, 100000), 106, 14215211),
    (14, 17, 13000000, Q(45400, 100000), 321, 2209358),
)
FLOORS = {
    (1, 3): (209581, 337908, 49696),
    (1, 14): (82206, 132923, 55990),
    (2, 3): (271307, 455608, 67555),
    (2, 14): (115573, 174499, 73182),
}


def verify_duals():
    """Extend the degree-seventeen rows by one length and recheck every local state."""
    rows = json.loads(Path(sv.__file__).with_suffix(".json").read_text())
    data = {(r, tuple(part)): vals for r, part, vals in rows}
    assert len(data) == len(rows) == 303
    for (r, part), vals in list(data.items()):
        if r == 8 and sum(part) <= 8:
            new = vals[:]
            new[1] += M
            data[9, part] = new
    out = []
    checks = 0
    with patch.object(lm, "BANDS", nine.BANDS):
        for r in range(3, 10):
            for m in range(18 - r):
                for part in lm.partitions(m):
                    groups = Counter(part)
                    if any(t < 2 for t in groups.values()):
                        continue
                    assert sum(part) == m and list(part) == sorted(part)
                    lam, ds = list(groups), list(groups.values())
                    ix = range(len(ds))
                    pairs = [(i, j) for i in ix for j in ix if i <= j]
                    vals = data.pop((r, part))
                    assert all(
                        type(t) is int and (i == 1 or t >= 0)
                        for i, t in enumerate(vals)
                    )
                    c, s, q, z = vals[:4]
                    us, vs = vals[4 : 4 + len(pairs)], vals[4 + len(pairs) :]
                    assert len(vs) == len(ds)
                    checks += sv.local_tests(
                        r, part, ds, lam, pairs, c, s, q, z, us, vs
                    )
                    cost = c * N + sum(v * t * D for v, t in zip(vs, ds, strict=True))
                    price = vs[:]
                    for (i, j), u in zip(pairs, us, strict=True):
                        cost += u * ds[i] * (ds[j] - (i == j)) * D
                        price[i] += u * (ds[j] - (i == j))
                        price[j] += u * (ds[i] - (i == j))
                    assert all(price[i] <= (M + z) * lam[i] for i in ix)
                    out.append((r, part, cost, s, q, z))
    assert not data and len(out) == 321 and checks == 702537
    print(
        "partitions, new length-nine, local tests:",
        len(out),
        sum(x[0] == 9 for x in out),
        checks,
    )
    return out


def moment(rows, dmax, gap, mom):
    result = []
    for r, part, cost, s, q, z in rows:
        m = sum(part)
        if r + m > dmax:
            continue
        margin = (
            M * ((r + m - 1) * D + A - 5 - gap)
            - cost
            - s * A
            - q * mom * N
            - z * ((17 - r - m) * D + E)
        )
        result.append((margin // M, r, part))
    return len(result), min(result)


def compare(sp, q):
    """Use one support for both populations across both degree ranges."""
    wc.support(sp)
    m, W, v, c, _ = sp
    Z, _, S = p.source(sp)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    J = h.tc.count(box, [wc.weight - W])
    scale = round(Q(7 * Z, 9 * J))
    assert 0 < scale * A < m * N and m + scale < h.B
    print("last degree, jets, tuples, scale, surplus", q, Z, J, scale, S)
    for d, hi, gap, mom, _, _ in SCHEMES:
        cell = d, 9, q, max(3 * d, 15)
        variance = mom - h.alpha**2
        assert 0 < variance < Q(1, 400) and h.gamma - gap > 4
        cutoff = (m - 1) * A + int(N * scale * variance)
        debit = J * N * (Q(9, 14) * scale**2 * variance + Q(3, 20) * scale)
        values = (
            S - h.loss(sp, cell, allowance=h.gamma - gap),
            S + (cutoff - m * A) * Z - debit - h.loss(sp, cell, cutoff=cutoff),
            S - h.loss(sp, cell, excess=(17 - d) * D + E),
        )
        floors = tuple(x // (m * Z) for x in values)
        assert floors == FLOORS[q, d] and min(floors) > 0
        print("lower cell, upper degree, floors", cell, hi, floors)
    ordinary = (S - h.loss(sp, (18, 9, q, 54))) // (m * Z)
    assert ordinary == {1: 64530, 2: 80814}[q] > 0
    cost = 2 * ceil(sv.charge(sp, 17, 9)) + 14
    assert (
        cost
        == {
            1: 5869552957060973243078321189847040014,
            2: 579950408862373493170736379985920014,
        }[q]
        < h.B
    )
    assert 2 * v <= 260000000 and 2 * W <= 156000000 and 14 <= N**2
    print(
        "degree 18 ordinary, aggregate pair, roots, charge through 17",
        ordinary,
        2 * v,
        2 * W,
        14,
        cost,
    )


def replay():
    """Check both last degrees inside wc.parameters(A)."""
    assert h.A == p.A == A and h.alpha == Q(A, N) and h.gamma == A - D + 4
    assert 6 * A >= N and 10 * (A - h.k) >= N and 150 * A + 300 * h.k * N < N * N * A
    assert lm is sv.lm and M == 10**10 and E == 600000000
    assert sorted(nine.BANDS) == list(range(3, 10)) and nine.BANDS[6][4] == 1
    nine.bands(last=2)
    rows = verify_duals()
    for d, hi, gap, mom, expected, minimum in SCHEMES:
        count, worst = moment(rows, hi, gap, mom)
        assert count == expected and worst[0] == minimum > 0
        print("degrees, rows, minimum and witness", d, hi, count, worst)
    assert nine.SMALL == (2560000, 1874400, 3448720, 347600, 12077600)
    assert nine.hh.MIDDLE == (256000, 184320, 345088, 26112, 1208320)
    compare(nine.SMALL, 1)
    compare(nine.hh.MIDDLE, 2)


if __name__ == "__main__":
    with wc.parameters(A):
        replay()
