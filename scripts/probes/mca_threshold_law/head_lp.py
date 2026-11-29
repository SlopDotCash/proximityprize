"""Exact LP capacity of a dyadic quotient head configuration.

A configuration is given on a quotient mu_M (s = n/M physical sites per quotient site).
For each quotient site y we list the admissible options:
    ('hole', labels)                 -- received pair matches no head
    (block_tuple, labels)            -- received pair equals the common value of the heads in block
Labels = number of distinct bad scalars that one physical site of this type supplies
(collinear family: 1 per covered non-unanimous site; noncollinear: number of distinct
foreign directions; hole: number of distinct head values).
Locator roots (common zeros of all heads): up to Rmax physical sites, options
   match-all (0 labels, +1 core to every head) or hole (1 label).

LP(e): maximize total labels subject to every head core >= T = n-e-1.
This is the exact capacity for collinear families (ThreeHeadRootScore /
FourHeadPartitionAllocation reconstruction) and a constructive lower bound in general.
"""
from fractions import Fraction as Fr
from exact_lp import lp_max



def _merge(sites, s, caps):
    """merge quotient sites with identical option lists (sum capacities)."""
    groups = {}
    order = []
    for yi, opts in enumerate(sites):
        key = tuple(sorted(repr((tuple(o[0]) if o[0] != 'hole' else ('hole',), o[1])) for o in opts))
        cap = s if caps is None else caps[yi]
        if key not in groups:
            groups[key] = [opts, 0]
            order.append(key)
        groups[key][1] += cap
    return [groups[k][0] for k in order], [groups[k][1] for k in order]

def _build(j, sites, s, n, Rmax, T, caps):
    sites, caps = _merge(sites, s, caps)
    var = []
    for yi, opts in enumerate(sites):
        for o in opts:
            var.append((yi, o))
    nv = len(var) + 2
    iym, iyh = len(var), len(var) + 1
    c = [o[1] for (_, o) in var] + [0, 1]
    A_ub, b_ub, A_eq, b_eq = [], [], [], []
    for yi in range(len(sites)):
        row = [0] * nv
        for vi, (y, o) in enumerate(var):
            if y == yi:
                row[vi] = 1
        A_ub.append(row); b_ub.append(s if caps is None else caps[yi])
    row = [0] * nv; row[iym] = 1; row[iyh] = 1
    A_ub.append(row); b_ub.append(Rmax)
    A_eq.append([1] * nv); b_eq.append(n)
    for h in range(j):
        row = [0] * nv
        for vi, (y, o) in enumerate(var):
            if o[0] != 'hole' and h in o[0]:
                row[vi] = -1
        row[iym] = -1
        A_ub.append(row); b_ub.append(-T)
    return c, A_ub, b_ub, A_eq, b_eq


def lp_capacity_float(j, sites, s, n, Rmax, T, caps=None):
    """same LP in floating point, all data scaled by 1/s (screening only)."""
    from float_lp import lp_max_float
    c, A_ub, b_ub, A_eq, b_eq = _build(j, sites, s, n, Rmax, T, caps)
    sc = float(s)
    st, val, x = lp_max_float(c, A_ub, [v / sc for v in b_ub], A_eq, [v / sc for v in b_eq])
    if st != 'optimal':
        return None
    return val * sc


def first_failure_fast(j, sites, M, n, k, B, Rmax=None, lo=0, hi=None, caps=None):
    """binary search with the float LP, then exact confirmation at e and e-1 (adjusting)."""
    s = n // M
    if hi is None:
        hi = n - k - 1
    def okf(e):
        v = lp_capacity_float(j, sites, s, n, Rmax, n - e - 1, caps)
        return v is not None and v > B + 0.5
    def oke(e):
        v = lp_capacity(j, sites, s, n, Rmax, n - e - 1, caps)
        return v is not None and v > B
    if not okf(hi) and not oke(hi):
        return None
    a, b = lo, hi
    while a < b:
        mid = (a + b) // 2
        if okf(mid):
            b = mid
        else:
            a = mid + 1
    e = a
    # exact correction (float may be off by a unit near the crossing)
    while e <= hi and not oke(e):
        e += 1
    while e > lo and oke(e - 1):
        e -= 1
    return e if e <= hi else None


def lp_capacity(j, sites, s, n, Rmax, T, caps=None):
    """sites: list of option lists (one per quotient site); caps: optional per-site physical
    capacities (default s).  Returns optimal labels or None."""
    sites, caps = _merge(sites, s, caps)
    var = []  # (site index, option)
    for yi, opts in enumerate(sites):
        for o in opts:
            var.append((yi, o))
    nv = len(var) + 2  # + y_match, y_hole (locator)
    iym, iyh = len(var), len(var) + 1
    c = [Fr(o[1]) for (_, o) in var] + [Fr(0), Fr(1)]
    A_ub, b_ub, A_eq, b_eq = [], [], [], []
    # per quotient site capacity
    for yi in range(len(sites)):
        row = [0] * nv
        for vi, (y, o) in enumerate(var):
            if y == yi:
                row[vi] = 1
        A_ub.append(row); b_ub.append(s if caps is None else caps[yi])
    # locator bound
    row = [0] * nv; row[iym] = 1; row[iyh] = 1
    A_ub.append(row); b_ub.append(Rmax)
    # all sites used
    row = [1] * nv
    A_eq.append(row); b_eq.append(n)
    # cores
    for h in range(j):
        row = [0] * nv
        for vi, (y, o) in enumerate(var):
            if o[0] != 'hole' and h in o[0]:
                row[vi] = -1
        row[iym] = -1
        A_ub.append(row); b_ub.append(-T)
    st, val, x = lp_max(c, A_ub, b_ub, A_eq, b_eq)
    if st != 'optimal':
        return None
    return val


def first_failure(j, sites, M, n, k, B, Rmax=None, lo=None, hi=None, caps=None):
    """least e with LP capacity > B (None if never within [lo,hi])."""
    s = n // M
    if lo is None:
        lo = 0
    if hi is None:
        hi = n - k - 1
    def cap(e):
        return lp_capacity(j, sites, s, n, Rmax, n - e - 1, caps)
    # capacity is nondecreasing in e (T decreases); binary search
    def ok(e):
        v = cap(e)
        return v is not None and v > B
    if not ok(hi):
        return None
    a, b = lo, hi
    while a < b:
        mid = (a + b) // 2
        if ok(mid):
            b = mid
        else:
            a = mid + 1
    return a


# ---------- option builders ----------

def collinear_site(values):
    """values: tuple of head values (hashable) at a quotient site, collinear family.
    Options: hole -> #distinct values; match block -> 1 label unless unanimous."""
    groups = {}
    for i, v in enumerate(values):
        groups.setdefault(v, []).append(i)
    blocks = [tuple(g) for g in groups.values()]
    opts = [('hole', len(blocks))]
    for b in blocks:
        opts.append((b, 0 if len(b) == len(values) else 1))
    return opts


def noncollinear_site_from_points(points, p):
    """points: list of (U,V) mod p. Options with labels = distinct foreign directions."""
    groups = {}
    for i, P in enumerate(points):
        groups.setdefault(P, []).append(i)
    blocks = [(P, tuple(g)) for P, g in groups.items()]
    opts = [('hole', len(blocks))]
    for P, b in blocks:
        dirs = set()
        for Q, g in blocks:
            if Q == P:
                continue
            du = (Q[0] - P[0]) % p
            dv = (Q[1] - P[1]) % p
            # projective class of (du,dv)
            if du != 0:
                inv = pow(du, p - 2, p)
                dirs.add((1, dv * inv % p))
            else:
                dirs.add((0, 1))
        opts.append((b, len(dirs)))
    return opts


def noncollinear_site_abstract(j, blocks, general=True):
    """abstract general-position site: blocks = list of tuples partitioning range(j);
    labels for matching block b = number of other blocks (distinct directions)."""
    opts = [('hole', len(blocks))]
    for b in blocks:
        opts.append((tuple(b), len(blocks) - 1))
    return opts
