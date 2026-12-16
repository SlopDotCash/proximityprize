#!/usr/bin/env python3
"""Small-scale analogue of the P1 rate-1/4 saturated common-factor witness, rebuilt from the
Lean definitions and checked against the literal MCA event by brute force:
for every claimed label gamma, compute the full agreement set S of the claimed head codeword
with u0 + gamma*u1, check |S| >= T and check that (u0|S, u1|S) is NOT a pair of
degree-<k restrictions (exact interpolation test).  Usage: m p [sample]
m must be a power of 4 (so that (m-1)/3 is an integer), p a prime = 1 mod 16m.
"""
import sys, random
if not 3 <= len(sys.argv) <= 4:
    sys.exit("usage: hi_witness_small_analog.py m p [sample]")
try:
    m = int(sys.argv[1]); p = int(sys.argv[2]); sample = int(sys.argv[3]) if len(sys.argv) > 3 else 0
except ValueError:
    sys.exit("usage: hi_witness_small_analog.py m p [sample]")
N = 16 * m; k = 4 * m; r = (m - 1) // 3; d = (m - 2) // 2
if m < 4 or m & (m - 1) or (m.bit_length() - 1) % 2 or sample < 0 or p <= N or (p - 1) % N:
    sys.exit("usage: hi_witness_small_analog.py m p [sample]")
inv = lambda a: pow(a % p, p - 2, p)
# generator of order N
def order_N_elem():
    for h in range(2, p):
        gg = pow(h, (p - 1) // N, p)
        if pow(gg, N // 2, p) != 1:
            return gg
g = order_N_elem()
z = pow(g, m, p); assert pow(z, 8, p) == p - 1
lam = (1 - z**2 - z**4 - z**6) * inv(2) % p
def A(w): return (w - 1) * (w - z) * (w - pow(z, 8, p)) % p
def Cf(w): return (w - pow(z, 3, p)) * (w - pow(z, 5, p)) * (w - pow(z, 7, p)) % p
def dirv(i, x):
    w = pow(x, m, p)
    return [0, (1 - lam) * A(w) % p, Cf(w)][i]
ordinaryLine = [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0]
ordinarySafeSource = [2, 2, 0, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0]
# FibreIndex: ('b', i, q) for i<3, q<r, then ('h',)
fibres = [('b', i, q) for i in range(3) for q in range(r)] + [('h',)]
def fibreNat(j): return r * j[1] + j[2] if j[0] == 'b' else 3 * r
coords = [(j, a) for j in fibres for a in range(16)]
dom = {e: pow(g, e[1] + 16 * fibreNat(e[0]), p) for e in coords}
assert len(set(dom.values())) == N
def lineAt(e):
    j, a = e
    if a == 15:
        return j[1] if j[0] == 'b' else None
    return ordinaryLine[a]
hole = (('h',), 15)
sel = [('b', 0, q) for q in range(r)] + [('b', 1, q) for q in range(d - r)]
assert len(sel) == d
commonRoots = {(j, 4) for j in sel} | {(j, 11) for j in sel}
newHoles = {(j, 13) for j in sel}
def Lval(x):
    out = 1
    for e in commonRoots:
        out = out * (x - dom[e]) % p
    return out
Lc = {e: Lval(dom[e]) for e in coords}
u0, u1 = {}, {}
for e in coords:
    x = dom[e]; li = lineAt(e)
    if e in newHoles:
        u0[e] = Lc[e] * x % p; u1[e] = Lc[e] * 2 % p
    elif li is None:
        u0[e] = Lc[e] * x % p; u1[e] = Lc[e] * 2 % p
    else:
        dv = dirv(li, x)
        u0[e] = Lc[e] * x * dv % p; u1[e] = Lc[e] * dv % p
T = 8 * m + r + d + 1
# labels: (gamma, head line i)
labels = []
for e in coords:
    if e in commonRoots or e in newHoles or e == hole:
        continue
    j, a = e
    src = ([1 if j[1] == 0 else 0][0]) if a == 15 else ordinarySafeSource[a]
    labels.append(((-dom[e]) % p, src, ('safe', a)))
for h in [hole] + sorted(newHoles):
    x = dom[h]
    for i in range(3):
        hv = dirv(i, x)
        gam = x * (hv - 1) * inv(2 - hv) % p
        labels.append((gam, i, ('unsafe', h[1])))
assert len(labels) == N + 2
gams = [l[0] for l in labels]
distinct = len(set(gams))
print("m", m, "N", N, "k", k, "T", T, "errors", N - T, "labels", len(labels), "distinct", distinct)
xs = [dom[e] for e in coords]
def in_rs(vals_on_S, S_pts):
    # exact test: interpolate degree<k on first k points (Newton), evaluate on the rest
    pts = S_pts[:k]; ys = vals_on_S[:k]
    coef = list(ys); n_ = len(pts)
    for jj in range(1, n_):
        for ii in range(n_ - 1, jj - 1, -1):
            coef[ii] = (coef[ii] - coef[ii - 1]) * inv(pts[ii] - pts[ii - jj]) % p
    def ev(x):
        acc = coef[-1]
        for ii in range(n_ - 2, -1, -1):
            acc = (acc * (x - pts[ii]) + coef[ii]) % p
        return acc
    return all(ev(x) == y for x, y in zip(S_pts[k:], vals_on_S[k:]))
idx = list(range(len(labels)))
if sample:
    random.seed(1)
    # always include every distinct label type
    types = {}
    for t_, l in enumerate(labels):
        types.setdefault(l[2], t_)
    idx = sorted(set(random.sample(idx, min(sample, len(idx))) + list(types.values())))
bad_ok = 0; minS = None
for t_ in idx:
    gam, i, typ = labels[t_]
    S = [e for e in coords if (dom[e] + gam) * dirv(i, dom[e]) * Lc[e] % p == (u0[e] + gam * u1[e]) % p]
    minS = len(S) if minS is None else min(minS, len(S))
    assert len(S) >= T, (typ, len(S))
    Spts = [dom[e] for e in S]
    joint = in_rs([u0[e] for e in S], Spts) and in_rs([u1[e] for e in S], Spts)
    assert not joint, typ
    bad_ok += 1
# head degree budget
assert 1 + 3 * m + 2 * d <= k - 1
print("checked labels:", bad_ok, "min |S|:", minS, "T:", T, "all events hold; distinct labels:", distinct, "N+2:", N + 2)
