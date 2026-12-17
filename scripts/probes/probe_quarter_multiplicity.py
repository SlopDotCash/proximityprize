#!/usr/bin/env python3
"""Two-order multiplicity proof and arithmetic for quarter-multiplicity.md.

All finite comparisons use integers or fractions. The two local substitution
routines use different expansions. The shape check uses ordinary partitions
and a product of local choices, independently of the Lean recursion.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil
from unittest.mock import patch

if __package__:
    from . import probe_quarter_sylvester as prev
else:
    import probe_quarter_sylvester as prev

if not __debug__:
    raise SystemExit("Run with assertions enabled")

tail, audit, r, q, p = prev.tail, prev.audit, prev.r, prev.q, prev.p
n, k, D = prev.n, prev.k, prev.D
GAIN = 120000
A = tail.old.A - GAIN
TWO = prev.TWO
SLOPE = (*TWO[:6], 42000, 2)
EDGE = 9 + F(200000000, D)


def parameters():
    uniform, rows = prev.parameters()
    uniform = list(uniform)
    uniform[0] = ("Primary", 67, 52, 14, 2290, 29, [])
    uniform[1] = ("Bridge", 80, 62, 17, 2410, 34, q.trans(1536, 80, 23))
    split = F(1579, 250)
    excess = (split - 4) * D // 3
    assert 4 < split < 8 and excess == 193 * D // 250
    uniform[3] = (*uniform[3][:-1], [(2, 2, 6, split), (2, 2, 6, 4, excess)])
    uniform[4] = (
        *uniform[4][:-1],
        [
            *uniform[4][-1][:-3],
            (222, 9, 4, 9),
            (218, 9, 4, 10),
            (215, 9, 4, F(107, 10)),
        ],
    )
    uniform[5] = (*uniform[5][:-1], [(2, 2, 5, EDGE), *uniform[5][-1][1:]])
    rows[1] = (*rows[1][:9], 600000000, *rows[1][10:])
    for j in (10, 11, 15):
        rows[j] = (*rows[j][:6], EDGE, *rows[j][7:])
    rows[12] = (*rows[12][:4], 221, *rows[12][5:])
    rows[14] = (*rows[14][:4], 217, 10, F(107, 10), *rows[14][7:])
    return tuple(uniform), rows


def local():
    fourth, mixed, third, square = (4, 0, 0), (2, 1, 0), (1, 0, 1), (0, 2, 0)
    for g in (4, 6, 7):
        targets = defaultdict(list)
        reduced = defaultdict(list)
        for i, j in product(range(g), repeat=2):
            if 4 * i + j < g:
                targets[j + 4].append({(i, j, *fourth): 1})
            if g < 6:
                continue
            if i + j < g - 2 or 2 * i + j < g:
                for mon in (third, square):
                    targets[j + 2].append({(i, j, *mon): 1})
            if i == 0 or i + j < 4 or 2 * i + j < g - 1:
                if (i, j) == (3, 0):
                    # With Q=0, 2R + y-shifted (6S + 4T) vanishes here.
                    target = {
                        (i, j, *mixed): 2,
                        (i, j + 1, *third): 6,
                        (i, j + 1, *square): 4,
                    }
                else:
                    target = {(i, j, *mixed): 1}
                reduced[j + 3].append(target)
        if g == 7:
            reduced[5].append({(2, 3, *third): 6, (2, 3, *square): 4})
            reduced[7].append({(1, 4, *mixed): 1, (1, 5, *square): 2})
        for group, omit in ((targets, ()), (reduced, (fourth,))):
            scales = set()
            for grade, req in sorted(group.items()):
                scales.update(
                    prev.prove_targets(g, grade, req, joint_two=True, omit=omit)
                )
            print(
                "order",
                g,
                "omitted",
                omit,
                "identities",
                sum(map(len, group.values())),
                "denominators",
                sorted(scales),
                flush=True,
            )
    vectors = ([2, 1, 1, 0, 0], [2, 2, 1, 0, 0], [2, 1, 1, 1, 0])
    orders = [prev.determinant(v[1:], v[:-1]) for v in vectors]
    assert orders == [3, 4, 4]
    print("quartic discriminants", orders, flush=True)


def partitions(n, largest):
    if n == 0:
        yield ()
    for m in range(min(n, largest), 0, -1):
        for rest in partitions(n - m, m):
            yield (m, *rest)


def costs(shape, cap, half):
    options = []
    saving = F(0)
    for m, d in shape:
        if d == 1:
            price = F(2 * m, 5)
        else:
            factor = 2 if half and d == 2 and m > 1 else 1
            price = F(m, 2 * (d - 1) * factor)
            saving += m * d - price * d * (d - 1)
            assert 2 * price * (d - 1) <= m
        assert 1680 % price.denominator == 0
        row = []
        for u in range(d + 1):
            for v in range(min(u, d - u) + 1):
                cost = price * (u if d == 1 else u * (u - 1) + v * v)
                row.append((m * u, m * (u + v), cost))
        options.append(row)
    best = [F(cap), F(cap)]
    for packet in product(*options):
        order = sum(x for x, _, _ in packet)
        weighted = sum(y for _, y, _ in packet)
        base = sum(w for _, _, w in packet)
        for j in (0, 1):
            z = max(0, 4 + j - order, ceil(F(cap - 3 + j - weighted, 2)))
            best[j] = min(best[j], base + z)
    low, high = best
    assert high >= low
    return F(49, 25) * low + 2 * high + saving - cap


def shapes():
    for cap, count in ((8, 67), (9, 97)):
        outcomes = {}
        for v in range(cap + 1):
            for part in partitions(v, v):
                shape = tuple(Counter(part).items())
                assert shape not in outcomes and sum(m * d for m, d in shape) == v
                outcomes[shape] = max(costs(shape, cap, half) for half in (False, True))
        assert len(outcomes) == count
        if cap == 9:
            assert outcomes.pop(((2, 4), (1, 1))) <= 0
        worst = min((value, shape) for shape, value in outcomes.items())
        assert worst[0] > F(3, 100)
        print("multiplicities", cap, "count", count, "min allowance", worst, flush=True)


def profiles(independent):
    prev.ranks(independent, agreements=A, profiles=(prev.BASE, prev.TILT))
    for h in (170, 214):
        for data in (TWO, SLOPE):
            values, beta, value = tail.rank_profile(h, data, independent, A)
            if data == TWO:
                assert n * beta >= 1920000 and min(values) >= 107000
                assert min(values[:6] + values[8:]) >= 1667000
                assert min(value(g, 10000) for g in (6, 7)) > 4000000
                assert tail.contact.M + 5 * data[6] == 1221780
            else:
                assert n * beta >= 4030000
                assert min(values[:4]) >= 13106000 and min(values[4:6]) >= 3106000
                assert values[6] >= 606000 and min(values[7:]) >= -350000
            print(
                "joint two",
                h,
                data[6],
                "count",
                len(values),
                "floors",
                [
                    min(w) // 1
                    for w in (
                        values[:4],
                        values[4:6],
                        [values[6]],
                        [values[7]],
                        values[8:],
                    )
                ],
                "n beta",
                n * beta // 1,
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--only", choices=("local", "contact", "uniform", "signed", "coverage", "audit")
    )
    mode = parser.parse_args().only
    independent = mode == "audit"
    assert (n, k, D, A) == (1073741824, 268435456, 268435455, 485523202)
    with prev.configured(gain=GAIN, primary=2290, bridge_entry=1536, plan=parameters):
        assert (67 * A - 1) // D == 121
        if mode in (None, "local", "contact", "audit"):
            local()
            shapes()
        if mode in (None, "contact", "audit"):
            prev.local()
            prev.determinants()
            prev.contact.local()
            profiles(independent)
        if mode in (None, "uniform", "audit"):
            p.uniform(independent=independent)
        if mode in (None, "signed", "audit"):
            tail.signed(independent, agreements=A, expected=987)
        if mode in (None, "coverage", "audit"):
            largest, triple = r.coverage()
            assert (largest, triple) == (
                154087741972353690189243326502508084000,
                (168, 33, 3),
            )
            bill = largest + n + 214 * k
            assert bill < q.B
            print("including identity labels", bill, "spare", q.B - bill, flush=True)
        if independent:
            p.low_degree_audit()
            with patch.object(audit, "exceptional_other", p.exceptional_other):
                audit.accounting()
                audit.cleared_degree()
        print("PASS", mode, A, n - A, n - A + 1, flush=True)


if __name__ == "__main__":
    main()
