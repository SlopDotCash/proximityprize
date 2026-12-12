"""For certified configurations, compute the map numerically over C and report the non-grid
roots of P, Q, P - Q (with multiplicity information): are they on the unit circle, roots of
unity, or grid points (ramification)?"""
import os
import sys
def _validate(argv):
    if len(argv) < 3:
        sys.exit("usage: extra_roots.py N M FILE [FILE ...]")
    try:
        n, m = int(argv[0]), int(argv[1])
    except ValueError:
        sys.exit("N and M must be integers")
    if n < 1 or m < 0:
        sys.exit("N must be positive and M non-negative")
    files = argv[2:]
    if len({os.path.realpath(f) for f in files}) != len(files):
        sys.exit("input files must not repeat an earlier file")
    for f in files:
        if not os.path.isfile(f) or os.path.getsize(f) == 0:
            sys.exit(f"input file is missing or empty: {f}")
    return n, m, files
_args = _validate(sys.argv[1:]) if __name__ == "__main__" else None
import cmath, json, collections
import numpy as np
from cb_lib import *
from post import process

def complex_map(S1, S2, S3, m, n):
    z = cmath.exp(2j * cmath.pi / n)
    rows = []
    for S, kind in ((S1, 0), (S2, 1), (S3, 2)):
        for i in S:
            x = z ** i
            pw = [x ** k for k in range(m + 1)]
            if kind == 0: rows.append(pw + [0] * (m + 1))
            elif kind == 1: rows.append([0] * (m + 1) + pw)
            else: rows.append(pw + [-v for v in pw])
    A = np.array(rows, dtype=complex)
    u, s, vh = np.linalg.svd(A)
    v = vh[-1].conj()
    return v[:m + 1], v[m + 1:], s[-1], s[-2] if len(s) > 1 else None

def classify_root(t, n):
    if abs(abs(t) - 1) > 1e-6:
        return "off-circle |%.4f|" % abs(t)
    ang = (cmath.phase(t) / (2 * cmath.pi) * n) % n
    if min(abs(ang - k) for k in range(n + 1)) < 1e-6:
        return "grid %d" % (round(ang) % n)
    for N in (2 * n, 4 * n, 3 * n, 6 * n, 12 * n):
        a2 = (cmath.phase(t) / (2 * cmath.pi) * N) % N
        if min(abs(a2 - k) for k in range(N + 1)) < 1e-6:
            return "root of unity order | %d" % N
    return "circle, angle %.5f (units 2pi/n)" % ang

def extra(S1, S2, S3, m, n):
    Pc, Qc, smin, s2 = complex_map(S1, S2, S3, m, n)
    out = {}
    for name, poly, S in (("P", Pc, S1), ("Q", Qc, S2), ("P-Q", Pc - Qc, S3)):
        c = np.trim_zeros(poly[::-1], 'f')
        rts = np.roots(c) if len(c) > 1 else []
        z = cmath.exp(2j * cmath.pi / n)
        grid = [z ** i for i in S]
        rest = list(rts)
        for g in grid:
            k = min(range(len(rest)), key=lambda q: abs(rest[q] - g))
            rest.pop(k)
        out[name] = [classify_root(t, n) for t in rest] + (["(degree drop %d)" % (m - (len(c) - 1))] if len(c) - 1 < m else [])
    return out, smin, s2

if __name__ == "__main__":
    n, m, files = _args
    p = 2013265921; g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    reported = 0
    for mr in sorted(out):
        for r, ok, key in sorted(out[mr], key=lambda z: -z[0]):
            if not ok: continue
            prof = tuple(len(s) for s in key)
            if sum(1 for a in prof if a == mr) != 1: continue  # one-full only
            S1, S2, S3 = [list(s) for s in key]
            ex, smin, s2 = extra(S1, S2, S3, mr, n)
            reported += 1
            print(f"n={n} m={mr} r={r} profile {prof}: extra roots {ex}  (sv {smin:.1e}, {s2:.1e})")
    if reported == 0:
        sys.exit(f"n={n} m={m}: no one-full certified configurations to report")
