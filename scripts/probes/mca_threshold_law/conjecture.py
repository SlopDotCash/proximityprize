"""Conjectured MCA first failure e*(n,k,B) = min over head-configuration families F of
e_F(B) = least e with cap_F(e) > B.   (Dyadic Head-Configuration Law, DHCL.)

Closed-form families
  H1   one head:                cap = e+1                                  (all e <= n-k-1)
  H1a  rate-1/2 apolar step:     cap(h-1) = h+2, h = n/4  (n >= 64)         [tree: exact at n=2^30]
  H2   two heads:               cap = 2(e+1)  for e >= ceil(N/2)            [proved: window theorems]
  H3   three heads, general:    cap = 3(e+1)  for e >= tau3                 [proved for e>=ceil(2N/3)]
         tau3 = ceil(2N/3) ('proved' variant) or n-1-floor((n+2k-2)/3) ('saturated' variant)
  P3   rate 1/2 power pencil:   cap = 3(e+1) for e >= h+1  (three collinear heads, X^{n/4} cosets)
  P4   rate 1/2 power quartet:  cap(e) >= 4h for e >= h+1 (four collinear heads; LP below)
  C    circuits:                cap = C(n,k+1) for e >= n-k-1  (q >= C(n,k+1)^2)
LP families (exact rational LP, head_lp.py), each at the largest admissible dyadic ratio:
  T3   three collinear heads on the mu_16 cubic pencil (ratio 3/16 * 2^-a)
  S4   four collinear heads, the mu_16 septic quartet (ratio 7/16 * 2^-a)
  Q4   planar cubic quartet of mu_16 (ratio 3/16 * 2^-a)
  T31  3+1 transverse on the cubic pencil (ratio 3/16 * 2^-a, embedded in mu_{16 2^a})
  L6   six cyclic Lagrange cubics on mu_8 (ratio 3/8 * 2^-a)
  L10  ten secants on five vertices of mu_8 (ratio 1/8 * 2^-a)
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: conjecture.py")

from math import comb
from functools import lru_cache
from head_lp import first_failure_fast as first_failure, collinear_site, noncollinear_site_abstract

def ceil_div(a, b):
    return -((-a) // b)

# ---------------- base configurations (quotient sites on mu_M0) ----------------
def base_T3():
    sites = []
    for y in range(16):
        if y in (0, 1, 8):      vals = (0, 0, ('a', y))
        elif y in (2, 9, 10):   vals = (0, ('b', y), 0)
        elif y in (3, 5, 7):    vals = (0, ('c', y), ('c', y))
        else:                   vals = (0, ('u', y), ('v', y))
        sites.append(vals)
    return 3, 16, 3, 'col', sites

def base_S4():
    cls = {}
    for jj in (0, 1, 8): cls[jj] = [[1, 2, 3], [0]]
    for jj in (2, 5, 10): cls[jj] = [[0, 2, 3], [1]]
    for jj in (4, 9, 12): cls[jj] = [[0, 1, 3], [2]]
    for jj in (6, 13, 14): cls[jj] = [[0, 1, 2], [3]]
    cls[3] = [[1, 3], [0], [2]]; cls[11] = [[0, 2], [1], [3]]
    cls[15] = [[0, 3], [1, 2]]; cls[7] = [[0], [1], [2], [3]]
    sites = []
    for y in range(16):
        vals = [None] * 4
        for bi, b in enumerate(cls[y]):
            for h in b:
                vals[h] = ('y', y, bi)
        sites.append(tuple(vals))
    return 4, 16, 7, 'col', sites

def base_Q4():
    pairs = {(0, 1): (0, 2, 4), (0, 2): (5, 13), (0, 3): (14,), (1, 2): (6,), (1, 3): (7, 15), (2, 3): (8, 10, 12)}
    sites = []
    for y in range(16):
        blocks = None
        for (a, b), ys in pairs.items():
            if y in ys:
                blocks = [(a, b)] + [(h,) for h in range(4) if h not in (a, b)]
        if blocks is None:
            blocks = [(h,) for h in range(4)]
        sites.append(blocks)
    return 4, 16, 3, 'gen', sites

def base_L6():
    sites = []
    for y in range(8):
        if y < 6:
            inc = tuple(sorted(i for i in range(6) if (y - i) % 6 in (0, 1, 2, 3)))
            sites.append([inc] + [(h,) for h in range(6) if h not in inc])
        else:
            sites.append([(h,) for h in range(6)])
    return 6, 8, 3, 'gen', sites

def base_L10():
    import itertools
    blocks = list(itertools.combinations(range(5), 2))
    sites = []
    for y in range(8):
        if y < 5:
            inc = tuple(i for i, b in enumerate(blocks) if y in b)
            sites.append([inc] + [(h,) for h in range(10) if h not in inc])
        else:
            sites.append([(h,) for h in range(10)])
    return 10, 8, 1, 'gen_secant', sites

BASES = {'T3': base_T3, 'S4': base_S4, 'Q4': base_Q4, 'L6': base_L6}

def build_sites(j, M0, kind, base, a):
    """embed base config of mu_M0 into mu_{M0 2^a} (base on the subgroup, other sites generic)."""
    M = M0 * (2 ** a)
    out = []
    for y in range(M):
        if y % (2 ** a) == 0:
            b = base[y // (2 ** a)]
        else:
            b = None
        if kind == 'col':
            vals = b if b is not None else tuple(('g', y, h) for h in range(j))
            out.append(collinear_site(vals))
        else:
            blocks = b if b is not None else [(h,) for h in range(j)]
            out.append(noncollinear_site_abstract(j, blocks))
    return M, out

@lru_cache(maxsize=None)
def lp_family_threshold(name, n, k, B, extra_dilations=1):
    j, M0, D0, kind, base = BASES[name]()
    best = None
    a0 = None
    for a in range(0, 12):
        M = M0 * 2 ** a
        if M > n:
            break
        if D0 * (n // M) <= k - 2:
            a0 = a
            break
    if a0 is None:
        return None
    for a in range(a0, a0 + 1 + extra_dilations):
        M = M0 * 2 ** a
        if M > n:
            break
        M, sites = build_sites(j, M0, kind, base, a)
        s = n // M
        Rmax = k - 2 - D0 * s
        e = first_failure(j, sites, M, n, k, B, Rmax=Rmax, lo=0)
        if e is not None and (best is None or e < best):
            best = e
    return best

@lru_cache(maxsize=None)
def T31_threshold(n, k, B):
    """3+1 transverse: cubic pencil embedded at the largest admissible ratio 3/(16 2^a)."""
    for a in range(0, 12):
        M = 16 * 2 ** a
        if M > n:
            return None
        s = n // M
        if 3 * s <= k - 2 - 1:
            break
    else:
        return None
    step = 2 ** a
    P_f = tuple(step * y for y in (0, 1, 8)); Q_f = tuple(step * y for y in (2, 9, 10)); PQ_f = tuple(step * y for y in (3, 5, 7))
    sites, caps = [], []
    gen_ids = [y for y in range(M) if y not in P_f + Q_f + PQ_f]
    for y in range(M):
        if y in P_f:      opts = [('hole', 2), ((0, 1, 3), 1), ((2,), 1)]
        elif y in Q_f:    opts = [('hole', 3), ((0, 2), 2), ((1,), 2), ((3,), 2)]
        elif y in PQ_f:   opts = [('hole', 3), ((1, 2), 2), ((0,), 2), ((3,), 2)]
        else:             opts = [('hole', 4), ((0,), 2), ((1,), 2), ((2,), 2), ((3,), 3)]
        sites.append(opts)
        caps.append(s - (1 if y in gen_ids[:2] else 0))
    for _ in range(2):
        sites.append([('hole', 3), ((2, 3), 1), ((0,), 1), ((1,), 1)]); caps.append(1)
    Rmax = k - 2 - 3 * s
    return first_failure(4, sites, M, n, k, B, Rmax=Rmax, lo=0, caps=caps)

def closed_families(n, k, B, tau3_variant='saturated'):
    N = n - k
    h = n // 4
    out = {}
    # circuits / capacity cap
    if B >= comb(n, k + 1):
        out['C'] = None  # never fails through radius one (large-field regime)
    else:
        out['C'] = n - k - 1
    # one head: least e with e+1 > B, i.e. e = B ; apolar step at rate 1/2
    out['H1'] = B if B <= n - k - 1 else None
    if 2 * k == n and n >= 64 and h + 2 > B and B >= h:  # cap(h-1)=h+2 > B
        out['H1a'] = h - 1
    # two heads
    e2 = max(ceil_div(N, 2), B // 2)
    out['H2'] = e2 if e2 <= n - k - 1 else None
    # three heads in general position
    if tau3_variant == 'proved':
        tau3 = ceil_div(2 * N, 3)
    else:
        tau3 = n - 1 - (n + 2 * k - 2) // 3
    e3 = max(tau3, B // 3)
    out['H3'] = e3 if (e3 <= n - k - 1 and k >= 2) else None
    if 2 * k == n and n >= 16:
        e = max(h + 1, B // 3)
        out['P3'] = e if e <= n - k - 1 else None
        if B < 4 * h:
            out['P4'] = h + 1
    return out

def conj_estar(n, k, B, use_lp=True, tau3_variant='saturated', verbose=False):
    fam = closed_families(n, k, B, tau3_variant)
    if use_lp and n >= 1024 and B >= n // 2:
        for name in ('T3', 'S4', 'Q4', 'L6'):
            fam[name] = lp_family_threshold(name, n, k, B)
        fam['T31'] = T31_threshold(n, k, B)
    vals = {f: e for f, e in fam.items() if e is not None}
    if not vals:
        return None, 'safe', fam
    e = min(vals.values())
    which = sorted(f for f, v in vals.items() if v == e)
    return e, '+'.join(which), fam

if __name__ == '__main__':
    n = 2 ** 30
    for c, B, name in [(2, n, 'P1 1/2'), (4, n, 'P1 1/4'), (8, n, 'P1 1/8'), (16, n, 'P1 1/16'),
                       (2, 2 * n, 'P2 1/2'), (4, 2 * n, 'P2 1/4'), (8, 2 * n, 'P2 1/8'), (16, 2 * n, 'P2 1/16')]:
        e, w, fam = conj_estar(n, n // c, B)
        print(name, e, w, {f: v for f, v in fam.items()})
