#!/usr/bin/env python3
"""Search for saturated (2,2)-curves on mu_N^2: F(x,Y) = f2(x) Y^2 + f1(x) Y + f0(x), deg f_i <= 2,
such that for EVERY x in mu_N both roots of F(x, Y) lie in mu_N (distinct roots).

Conjecture (saturation rigidity, transfer-point-counting.md 3.5): a non-toric saturated component
has chi >= n a.  A (2,2)-curve has chi <= 8, so for N = 8 (n a = 16) the conjecture predicts that
every saturated (2,2)-curve is toric (union of toric lines); Corvaja-Zannier alone only requires
chi >= 16/3.  Reducible saturated (2,2)-curves are unions of saturated Mobius graphs, which are
toric for N >= 3, so any non-toric hit is irreducible.

Method: prescribe the root pairs at 4 values of x (pair at x = 1 normalised to contain y = 1 by
rotating y), solve the 8 linear conditions on the 9 coefficients, check the remaining x.
Usage: python3 tpc_saturated22.py N p
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 3):
    _sys.exit("usage: tpc_saturated22.py N P")

import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tpc_cyclo import valid_field


def root_of_unity(N, p):
    for g in range(2, p):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            return z
    raise ValueError


def nullspace(rows, ncols, p):
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        iv = pow(rows[r][c], p - 2, p)
        rows[r] = [v * iv % p for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, c in enumerate(piv):
            v[c] = (-rows[i][fc]) % p
        basis.append(v)
    return basis


def main():
    try:
        N, p = int(sys.argv[1]), int(sys.argv[2])
    except ValueError:
        sys.exit("usage: tpc_saturated22.py N P")
    if N < 4 or not valid_field(N, p):
        sys.exit("usage: tpc_saturated22.py N P")
    z = root_of_unity(N, p)
    dom = [pow(z, i, p) for i in range(N)]
    mus = set(dom)
    pairs = list(itertools.combinations(range(N), 2))
    xs = [0, 1, 2, 3]  # exponents of the 4 prescribed x values
    found = set()
    tested = 0
    first_pairs = [pr for pr in pairs if 0 in pr]
    for prs in itertools.product(first_pairs, pairs, pairs, pairs):
        tested += 1
        rows = []
        for xe, (i, j) in zip(xs, prs):
            x = dom[xe]
            s = (dom[i] + dom[j]) % p
            q = dom[i] * dom[j] % p
            # coefficient vector order: f2_0,f2_1,f2_2, f1_0,f1_1,f1_2, f0_0,f0_1,f0_2
            pw = [1, x, x * x % p]
            # f1(x) + s f2(x) = 0 ;  f0(x) - q f2(x) = 0
            rows.append([s * w % p for w in pw] + pw + [0, 0, 0])
            rows.append([(-q) * w % p for w in pw] + [0, 0, 0] + pw)
        for v in nullspace(rows, 9, p):
            f2, f1, f0 = v[0:3], v[3:6], v[6:9]
            ok = True
            for xe in range(N):
                x = dom[xe]
                a = (f2[0] + f2[1] * x + f2[2] * x * x) % p
                b = (f1[0] + f1[1] * x + f1[2] * x * x) % p
                c = (f0[0] + f0[1] * x + f0[2] * x * x) % p
                if a == 0:
                    ok = False
                    break
                roots = [y for y in dom if (a * y * y + b * y + c) % p == 0]
                if len(roots) != 2:
                    ok = False
                    break
            if not ok:
                continue
            # normalise and record
            lead = next(t for t in v if t)
            il = pow(lead, p - 2, p)
            found.add(tuple(t * il % p for t in v))
    # classify: toric iff F factors as product of two toric (1,1) forms (y - c x) or (x y - c)
    def is_toric(v):
        f2, f1, f0 = v[0:3], v[3:6], v[6:9]
        # coefficient of x^i y^j: F_ij
        F = {(i, 2): f2[i] for i in range(3)}
        F.update({(i, 1): f1[i] for i in range(3)})
        F.update({(i, 0): f0[i] for i in range(3)})
        nz = {k for k, t in F.items() if t % p}
        # product of two toric binomials has support among {y^2, x y, x^2} or {x^2y^2, xy, 1}
        # or {x y^2 ... } mixes: (y - a x)(x y - b) = x y^2 - b y - a x^2 y + a b x
        allowed = [{(0, 2), (1, 1), (2, 0)}, {(2, 2), (1, 1), (0, 0)}, {(1, 2), (0, 1), (2, 1), (1, 0)}]
        return any(nz <= A for A in allowed)
    tor = sum(1 for v in found if is_toric(v))
    print(f"N={N} p={p}: tested {tested} prescriptions; saturated (2,2) curves found: {len(found)}; "
          f"toric: {tor}; non-toric: {len(found) - tor}")
    for v in found:
        if not is_toric(v):
            print("  non-toric example coefficients (f2|f1|f0, low->high in x):", v)
            break


if __name__ == "__main__":
    main()
