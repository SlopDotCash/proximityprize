#!/usr/bin/env python3
"""Enumerate split pencils of degree d (>= 3 disjoint full fibres) on mu_N over F_p.

For each pencil class (up to rotation x -> zeta^r x and inversion x -> 1/x) report:
  k      number of full fibres in mu_N,
  decks  toric deck transformations (rotations / reflections) preserving phi,
  Xi     number of ordered off-diagonal pairs (x, y) in mu_N^2 with phi(x) = phi(y),
  char0  whether the three locators are linearly dependent over Q(zeta_N) (exact).
Results are written as JSON lines for the profile script.

Usage: python3 tpc_enum.py N d p out.jsonl
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tpc_cyclo import Cyc, valid_field


def root_of_unity(N, p):
    for g in range(2, p):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            return z
    raise ValueError


def poly_from_roots(roots, p):
    c = [1]
    for r in roots:
        new = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            new[i + 1] = (new[i + 1] + a) % p
            new[i] = (new[i] - a * r) % p
        c = new
    return c


def ev(c, x, p):
    v = 0
    for a in reversed(c):
        v = (v * x + a) % p
    return v


def canon(fibres, N):
    best = None
    for inv in (False, True):
        for r in range(N):
            fs = []
            for f in fibres:
                g = sorted(((-e if inv else e) + r) % N for e in f)
                fs.append(tuple(g))
            key = tuple(sorted(fs))
            if best is None or key < best:
                best = key
    return best


def main():
    if len(sys.argv) != 5:
        sys.exit("usage: tpc_enum.py N d p out.jsonl")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
        sys.exit("usage: tpc_enum.py N d p out.jsonl")
    try:
        N, d, p = map(int, sys.argv[1:4])
    except ValueError:
        sys.exit("N, d and p must be integers")
    out = sys.argv[4]
    if not valid_field(N, p):
        sys.exit("N must be a power of two >= 2, and p a prime congruent to 1 mod N")
    if d < 3 or 3 * d > N:
        sys.exit("d must be at least 3 with 3d <= N: three disjoint full "
                 "fibres cannot fit otherwise")
    protected = {os.path.realpath(__file__),
                 os.path.realpath(os.path.join(
                     os.path.dirname(os.path.abspath(__file__)),
                     "tpc_cyclo.py"))}
    if (not out or out.endswith(os.sep) or os.path.islink(out)
            or os.path.realpath(out) in protected
            or (os.path.lexists(out) and (not os.path.isfile(out)
                                           or os.stat(out).st_nlink > 1))):
        sys.exit(f"output path must be a file other than the source: {out!r}")
    parent = os.path.dirname(out) or "."
    if not os.path.isdir(parent) or not os.access(parent, os.W_OK):
        sys.exit(f"output parent directory is not writable: {parent}")
    if os.path.lexists(out) and not os.access(out, os.W_OK):
        sys.exit(f"output file is not writable: {out}")
    z = root_of_unity(N, p)
    dom = [pow(z, i, p) for i in range(N)]
    C = Cyc(N)
    classes = {}
    rest_all = set(range(N))
    for Arest in itertools.combinations(range(1, N), d - 1):
        A = (0,) + Arest
        ZA = poly_from_roots([dom[e] for e in A], p)
        others = sorted(rest_all - set(A))
        ZAv = {e: ev(ZA, dom[e], p) for e in others}
        for B in itertools.combinations(others, d):
            if B[0] < 0:
                continue
            ZB = poly_from_roots([dom[e] for e in B], p)
            rest = [e for e in others if e not in B]
            vals = {}
            for e in rest:
                zb = ev(ZB, dom[e], p)
                val = ZAv[e] * pow(zb, p - 2, p) % p
                vals.setdefault(val, []).append(e)
            fulls = [tuple(v) for v in vals.values() if len(v) == d]
            if not fulls:
                continue
            # all full fibres of this pencil: A, B and fulls
            fibres = [A, tuple(B)] + fulls
            key = canon(fibres, N)
            if key in classes:
                continue
            # pencil data
            phi_vals = {}
            for e in range(N):
                zb = ev(ZB, dom[e], p)
                if zb == 0:
                    phi_vals[e] = 'inf'
                else:
                    phi_vals[e] = ZAv.get(e, ev(ZA, dom[e], p)) * pow(zb, p - 2, p) % p
            groups = {}
            for e, v in phi_vals.items():
                groups.setdefault(v, []).append(e)
            Xi = sum(len(g) * (len(g) - 1) for g in groups.values())
            # toric decks: rotation by r preserving the partition into phi-level sets
            # (necessary and sufficient when the full fibres determine phi: check on all of mu_N)
            level = {e: phi_vals[e] for e in range(N)}
            # strict decks: phi(zeta^r x) = phi(x) (resp. phi(zeta^r / x) = phi(x)); three
            # fixed full fibres determine the pencil, so checking them is sufficient.
            fullpts = [e for g in groups.values() if len(g) == d for e in g]
            rot = [r for r in range(1, N)
                   if all(level[(e + r) % N] == level[e] for e in fullpts)]
            refl = [r for r in range(N)
                    if all(level[(r - e) % N] == level[e] for e in fullpts)]
            # exact characteristic-0 dependence of the first three full fibres
            L = [C.locator(f) for f in fibres[:3]]
            # rank of 3 x (d+1) matrix over Q(zeta): test all 3x3 minors
            dep = True
            for cols in itertools.combinations(range(d + 1), 3):
                M = [[L[i][c] for c in cols] for i in range(3)]
                if not C.is_zero(C.det3(M)):
                    dep = False
                    break
            classes[key] = dict(fibres=[list(f) for f in key], k=len(fibres), Xi=Xi,
                                rot_decks=rot, refl_decks=refl, char0=dep,
                                level_sizes=sorted(len(g) for g in groups.values()))
    with open(out, 'w') as fh:
        for v in classes.values():
            fh.write(json.dumps(v) + '\n')
    n0 = sum(1 for v in classes.values() if v['char0'])
    print(f"N={N} d={d} p={p}: {len(classes)} pencil classes, {n0} hold in char 0")
    from collections import Counter
    print(Counter((v['k'], v['char0'], len(v['rot_decks']) > 0 or len(v['refl_decks']) > 0)
                  for v in classes.values()))


if __name__ == '__main__':
    main()
