#!/usr/bin/env python3
"""Exact replay of FixedHasseQuarterSafety, including failed next-error controls.

The fallback prices and interpolation counts reuse the existing exact mirror.
The new fixed-Hasse price is implemented here directly from its Lean definition.
This probe is not trusted by Lean and makes no global optimality claim.
"""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "p2_written_floors"))
from mirror import (N, BUDGET, sub, chain_price, shape_ok, head_mass, j_bound,
                    lin_gap, weight)

WINDOW = {'e': 530004682,
 'H': 11041765,
 'c': 543737095,
 'J': 40,
 'caps': [0, 530004683, 1060009366, 1569415632, 1665103657, 1713019688, 1756311432],
 'prims': [[20, 39, 12396, 0],
           [20, 38, 11499, 1],
           [20, 37, 10688, 1],
           [20, 36, 9960, 1],
           [20, 35, 9313, 1],
           [20, 34, 8745, 1],
           [20, 33, 8254, 1]],
 'comps': [[38, 76, 1070, 0],
           [38, 74, 1017, 2],
           [38, 72, 969, 2],
           [38, 70, 927, 2],
           [39, 71, 890, 2],
           [40, 71, 859, 2],
           [40, 68, 834, 2]],
 'Ls': [11041765, 11041765, 11041765, 11041765, 11041765, 11041765, 11041765],
 'jets': [[1, 1, 0, 20598692],
          [30, 21, 8, 1033017149153],
          [29, 21, 8, 862616804846],
          [28, 20, 8, 699037524140],
          [27, 19, 6, 681250147592],
          [24, 17, 4, 512767128169],
          [23, 16, 3, 465925618296]],
 'levels': [[[33, 24], [32, 23], [16, 11], [8, 6], [4, 3], [2, 2], [1, 1]],
            [[32, 23], [31, 22], [15, 11], [7, 5], [3, 2], [1, 1]],
            [[31, 22], [30, 21], [15, 11], [7, 5], [3, 2], [1, 1]],
            [[30, 21], [18, 13], [10, 7], [6, 4], [3, 2], [1, 1]],
            [[30, 21], [29, 21], [14, 10], [7, 5], [3, 2], [1, 1]],
            [[29, 21], [17, 12], [10, 7], [6, 4], [3, 2], [1, 1]],
            [[29, 21], [28, 20], [14, 10], [7, 5], [3, 2], [1, 1]]]}

def ceil_div(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def nat_div(a, b):
    return a // b if b else 0


def jet_room(s, a, h, r, C, ell, D, n, d, t):
    P, M = h * comb(r + 2, 2), comb(s + 2, 2)
    V = h * r * (r + 1) * (r + 2) // 3
    return (a <= s and h * (r + 1) <= s + 1 and P < M and D > 0 and
            comb(a + 2, 3) * n + s * (s + 1) * (s + 2) // 3 * d +
            a * P * ell + C * V + D <= a * M * t + V * d)


def section_price(jet, h, n, d, W, m, b):
    s, a, r, D = jet
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    k = sub(comb(s + 2, 2), h * comb(r + 2, 2))
    den = nat_div(sub(D, 1), k) + 1
    return (G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(m, b + 1)) +
            (a * (G + m) * n + s * C0) // den)


def all_degree_price(jet, h, C, ell, n, d, t, W, m, b, levels):
    s, a, r, D = jet
    base = chain_price(levels, n, d, t, W, m, b)
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    if not (jet_room(s, a, h, r, C, ell, D, n, d, t) and m * sub(m, 1) <= max(A, b)):
        return base
    z = s * sub(s, 1)
    low = chain_price(levels, n, d, t, W, z, b) if b <= z else 0
    return min(base, max(section_price(jet, h, n, d, W, m, b), low))


def verify_window():
    n, d, e = N, N // 4 - 1, WINDOW['e']
    t, c, H, J = n - e, WINDOW['c'], WINDOW['H'], WINDOW['J']
    assert H > 0 and c == t - e // H and n + 2 * d < 3 * c
    assert d < t and n * d < t * t and J == j_bound(n, d, c)
    caps = [max(head_mass(n, e, d, c, j) for j in range(J) if min(j, 6) == p)
            for p in range(7)]
    assert caps == WINDOW['caps']
    expected = [925174336, 1321691493, 1730521649, 2132868570,
                2147433226, 2141734359, 2141932317]
    count, maxima = 0, []
    for p, (pr, co, L, jet, levels) in enumerate(zip(
            WINDOW['prims'], WINDOW['comps'], WINDOW['Ls'], WINDOW['jets'], WINDOW['levels'])):
        assert shape_ok(pr, n, d, t, c, p) and shape_ok(co, n, d, t, c, p)
        assert H <= L and pr[1] * co[2] + co[1] * pr[2] <= L
        assert 1 <= co[2] < L + 1 and lin_gap(n, d, t, co[2], L)
        s, a, r, D = jet
        assert jet_room(s, a, p, r, c, t-c, D, n, d, t)
        W0 = weight(pr, t, d, p) - 1
        base = caps[p] + pr[2]
        assert base <= BUDGET
        rows = []
        for l in range(pr[1] + 1):
            for b in range(1, l + 1):
                W = sub(W0, (l-b)*d)
                new = all_degree_price(jet, p, c, t-c, n, d, t, W, co[2], b, levels)
                old = chain_price(levels, n, d, t, W, co[2], b)
                assert new <= old
                cost = L if b <= 1 else max(L, new)
                assert l * cost <= b * (2147433226 - base), (p, l, b)
                rows.append((base + ceil_div(l*cost, b), l, b))
                count += 1
        worst = max(rows)
        assert worst[0] == expected[p], (p, worst)
        maxima.append(worst)
        print(f'p={p}: max={worst[0]}, (l,b)={worst[1:]}, jets={jet}')
    char = max((2*pr[1]-2)*(weight(pr,t,d,p)-1) for p,pr in enumerate(WINDOW['prims']))
    assert char == 826480455764
    assert max(x[0] for x in maxima) == 2147433226
    # The improvement is used: the old unanchored price fails this exact row.
    p = 4
    pr, co, levels = WINDOW['prims'][p], WINDOW['comps'][p], WINDOW['levels'][p]
    W = weight(pr, t, d, p)-1
    old = caps[p]+pr[2]+chain_price(levels,n,d,t,W,co[2],35)
    assert old > BUDGET
    print(f'{count} nonzero degree rows checked; margin={BUDGET-maxima[4][0]}; old p=4 row={old}')
    return count


def boundaries():
    n, d = N, N//4-1
    t, c, p = 543737141, 543737094, 4
    assert not shape_ok(WINDOW['comps'][4], n, d, t, c, p)
    co = (39, 71, 891, 2)
    assert shape_ok(co,n,d,t,c,p)
    pr, levels = WINDOW['prims'][4], WINDOW['levels'][4]
    jet = (27,19,6,681250140326)
    next_price = 1665103663+pr[2]+all_degree_price(jet,p,c,t-c,n,d,t,
                weight(pr,t,d,p)-1,co[2],35,levels)
    assert next_price == 2147986033 > BUDGET
    print(f'next error: old companion fails; repaired row={next_price} (parameter obstruction only)')
    # Characteristic-free algebra tests live in the frozen fixed-Hasse probe.
    # Here check the arithmetic guard boundaries of the new consumer.
    assert not jet_room(1,1,3,0,1,0,1,1,0,1)  # all columns fixed
    assert not jet_room(1,1,1,0,1,0,0,1,0,1)  # zero reserve
    assert jet_room(1,1,0,0,1,0,1,1,0,1)      # empty fixed family
    # The critical production row exactly saturates the collinear jet condition.
    s,a,r,D = WINDOW['jets'][4]
    assert 4*(r+1) == s+1
    # Strict integer-discard gain on an elementary boundary, with no floats.
    assert 8//ceil_div(4,3) == 4 < 3*8//4 == 6


def written_obstruction():
    b,W,m,d,n = 105,28857118954,7750,268435455,N
    A=(2*b-2)*W-b*(b-1)*d
    G=(2*b-2)*m-b*(b-1)
    C0=2*A*G+2*W*m
    proposed=4762450266467
    assert C0 == 9834170407245664120
    assert ceil_div(C0,m) == 1268925213838151
    assert m*proposed < C0
    assert 266*m*proposed < C0 < 267*m*proposed
    value=section_price((24,17,6,452387951812),3,n,d,W,m,b)
    assert value == 125792317940
    print(f'written target: log height={C0}, proposed total={m*proposed}; '
          f'available component bound={value}>2^31')


if __name__ == '__main__':
    verify_window()
    boundaries()
    written_obstruction()
    print('PASS: exact replay only; universal claims are the Lean theorems.')
