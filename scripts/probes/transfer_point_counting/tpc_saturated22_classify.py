#!/usr/bin/env python3
"""Classify the saturated (2,2)-curves on mu_N^2 found by tpc_saturated22.py.
For each curve F(x,Y) = f2 Y^2 + f1 Y + f0 decide: horizontal/vertical line factors, toric (1,1)
factors y = c x, x y = c (c in mu_N); otherwise irreducible, then genus from the binary quartic
Delta = f1^2 - 4 f0 f2 (double cover of P^1_x) and |S| (places with x or y in {0, inf}).
Usage: python3 tpc_saturated22_classify.py N p
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 3):
    _sys.exit("usage: tpc_saturated22_classify.py N P")

import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
import tpc_saturated22 as T
from tpc_cyclo import valid_field

def run(N, p):
    z = T.root_of_unity(N, p)
    dom = [pow(z, i, p) for i in range(N)]
    import itertools
    pairs = list(itertools.combinations(range(N), 2))
    first_pairs = [pr for pr in pairs if 0 in pr]
    found = set()
    for prs in itertools.product(first_pairs, pairs, pairs, pairs):
        rows = []
        for xe, (i, j) in zip([0, 1, 2, 3], prs):
            x = dom[xe]; s = (dom[i] + dom[j]) % p; q = dom[i] * dom[j] % p
            pw = [1, x, x * x % p]
            rows.append([s * w % p for w in pw] + pw + [0, 0, 0])
            rows.append([(-q) * w % p for w in pw] + [0, 0, 0] + pw)
        for v in T.nullspace(rows, 9, p):
            ok = True
            for x in dom:
                a = (v[0] + v[1] * x + v[2] * x * x) % p
                b = (v[3] + v[4] * x + v[5] * x * x) % p
                c = (v[6] + v[7] * x + v[8] * x * x) % p
                if a == 0 or len([y for y in dom if (a * y * y + b * y + c) % p == 0]) != 2:
                    ok = False; break
            if ok:
                lead = next(t for t in v if t); il = pow(lead, p - 2, p)
                found.add(tuple(t * il % p for t in v))
    def F(v, x, y):
        f2 = v[0] + v[1] * x + v[2] * x * x; f1 = v[3] + v[4] * x + v[5] * x * x; f0 = v[6] + v[7] * x + v[8] * x * x
        return (f2 * y * y + f1 * y + f0) % p
    rnd = [12345 + 7 * i for i in range(6)]  # generic test points for identical vanishing
    def vanishes_on(fun):
        return all(fun(t) == 0 for t in rnd)
    stats = Counter(); examples = {}
    for v in found:
        kind = None
        if any(vanishes_on(lambda t, c=c: F(v, t, c)) for c in dom):
            kind = 'horizontal line factor'
        elif any(vanishes_on(lambda t, c=c: F(v, t, c * t % p)) for c in dom):
            kind = 'toric factor y=cx'
        elif any(vanishes_on(lambda t, c=c: F(v, t, c * pow(t, p - 2, p) % p) * t * t % p) for c in dom):
            kind = 'toric factor xy=c'
        else:
            # binary quartic Delta(x) = f1^2 - 4 f0 f2 as coefficients low->high, degree 4 form
            f2 = v[0:3]; f1 = v[3:6]; f0 = v[6:9]
            def mul(a, b):
                r = [0] * (len(a) + len(b) - 1)
                for i, s in enumerate(a):
                    for j, t in enumerate(b):
                        r[i + j] = (r[i + j] + s * t) % p
                return r
            D = [(a - 4 * b) % p for a, b in zip(mul(f1, f1), mul(f0, f2))]
            # multiplicity structure of the binary form D (degree 4, root at inf if D[4] == 0)
            def gcd(a, b):
                a = a[:]; b = b[:]
                def tr(c):
                    while len(c) > 1 and c[-1] == 0: c.pop()
                    return c
                a = tr(a); b = tr(b)
                while b != [0]:
                    # a mod b
                    a = a[:]
                    ib = pow(b[-1], p - 2, p)
                    while len(a) >= len(b) and a != [0]:
                        cft = a[-1] * ib % p; k = len(a) - len(b)
                        for i, t in enumerate(b): a[i + k] = (a[i + k] - cft * t) % p
                        a = tr(a)
                        if len(a) < len(b): break
                    a, b = b, a
                return a
            deg = max(i for i, t in enumerate(D) if t) if any(D) else -1
            if deg < 0:
                kind = 'Delta = 0 (reducible)'
            else:
                Dp = [i * D[i] % p for i in range(1, len(D))]
                g = gcd(D[:deg + 1], Dp[:deg] if deg > 0 else [0])
                gdeg = len(g) - 1
                inf_mult = 4 - deg
                # squarefree finite part and multiplicity at infinity
                if gdeg == 0 and inf_mult <= 1:
                    genus = 1
                else:
                    genus = 'singular(%d,%d)' % (gdeg, inf_mult)
                # |S|
                def nroots_binary(a, b, c):  # a Y^2 + b Y + c as binary form
                    if a == 0 and b == 0 and c == 0: return None
                    disc = (b * b - 4 * a * c) % p
                    return 1 if disc == 0 else 2
                n_x0 = nroots_binary(f2[0], f1[0], f0[0]); n_xi = nroots_binary(f2[2], f1[2], f0[2])
                n_y0 = nroots_binary(f0[2], f0[1], f0[0]); n_yi = nroots_binary(f2[2], f2[1], f2[0])
                corners = [f0[0] == 0, f2[0] == 0, f0[2] == 0, f2[2] == 0]  # (0,0),(0,inf),(inf,0),(inf,inf)
                S = n_x0 + n_xi + n_y0 + n_yi - sum(corners)
                even_x = (v[1] == 0 and v[4] == 0 and v[7] == 0)
                kind = f'irreducible genus={genus} |S|={S} chi={(2*genus-2+S) if isinstance(genus,int) else "?"} even_in_x={even_x}'
        stats[kind] += 1
        examples.setdefault(kind, v)
    print(f"N={N} p={p}: {len(found)} saturated (2,2)-curves")
    for k, c in stats.most_common():
        print(f"  {c:4d}  {k}")
    return examples

if __name__ == '__main__':
    try:
        N, p = int(sys.argv[1]), int(sys.argv[2])
    except ValueError:
        sys.exit("usage: tpc_saturated22_classify.py N P")
    if N < 4 or not valid_field(N, p):
        sys.exit("usage: tpc_saturated22_classify.py N P")
    ex = run(N, p)
    for k, v in ex.items():
        if k.startswith('irreducible'):
            print('example', k, v)
