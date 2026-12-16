#!/usr/bin/env python3
"""Small-field analogue of the four-hole stratum at the second half-rate count.

On mu_n (n = 4h) inside F_p, a pencil with four full fibers of degree h-1 gives four
polynomials f_0 = 0, f_1 = L2 L3, f_2 = beta L1 L3, f_3 = delta L1 L2 of degree 2h-2 = k-2
whose values split exactly 3+1 at every fiber point. The four leftover sites are holes.
The allocation has cores 3(h-1) = T at e = h+2 and capacity n + 12.

This script (n = 16, h = 4, k = 8):
  1. searches every prime p = 1 mod 16 up to PMAX for four pairwise disjoint 3-subsets of
     mu_16 whose monic locators lie in one pencil (collinear coefficient vectors);
  2. for each prime with p > (n+12)^2 builds the FourHeadWitness received pair and counts the
     literal MCA-bad scalars at e = 6 (agreement >= 10) and at e = 5 by an exact method
     (every bad scalar is read off some 8-subset interpolant; see count_bad).
Exact integer arithmetic throughout.
"""
import itertools, sys

N, H, K = 16, 4, 8
if len(sys.argv) > 2:
    sys.exit("usage: probe_four_fiber_pencil_small.py [PMAX]")
if len(sys.argv) > 1 and not (sys.argv[1].isascii() and sys.argv[1].isdigit()):
    sys.exit("usage: probe_four_fiber_pencil_small.py [PMAX]")
try:
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
except ValueError:
    sys.exit("usage: probe_four_fiber_pencil_small.py [PMAX]")
if PMAX < 0:
    sys.exit("usage: probe_four_fiber_pencil_small.py [PMAX]")

def primes_1mod(m, pmax):
    out = []
    for p in range(m + 1, pmax + 1, m):
        if all(p % q for q in range(2, int(p**0.5) + 1)):
            out.append(p)
    return out

def mu_gen(p, m):
    for g in range(2, p):
        z = pow(g, (p - 1) // m, p)
        if all(pow(z, m // q, p) != 1 for q in (2,)):  # m is a power of two
            return z
    raise ValueError

def polymul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r

def locator(S, p):
    r = [1]
    for s in S:
        r = polymul(r, [(-s) % p, 1], p)
    return r  # low-to-high coefficients

def ev(poly, x, p):
    r = 0
    for c in reversed(poly):
        r = (r * x + c) % p
    return r

def four_fiber_pencils(p):
    z = mu_gen(p, N)
    pts = [pow(z, i, p) for i in range(N)]
    subsets = list(itertools.combinations(range(N), 3))
    vec = {}
    for S in subsets:
        L = locator([pts[i] for i in S], p)
        vec[S] = tuple(L[:3])  # constant, X, X^2 coefficients (monic cubic)
    lines = {}
    for A, B in itertools.combinations(subsets, 2):
        if set(A) & set(B):
            continue
        va, vb = vec[A], vec[B]
        d = [(x - y) % p for x, y in zip(va, vb)]
        piv = next(i for i in range(3) if d[i])
        inv = pow(d[piv], p - 2, p)
        dn = tuple(x * inv % p for x in d)
        lam = vb[piv] * pow(dn[piv], p - 2, p) % p
        base = tuple((vb[i] - lam * dn[i]) % p for i in range(3))
        lines.setdefault((dn, base), set()).update([A, B])
    found = []
    for key, sets in lines.items():
        sets = sorted(sets)
        if len(sets) < 4:
            continue
        for quad in itertools.combinations(sets, 4):
            u = set()
            ok = True
            for S in quad:
                if u & set(S):
                    ok = False
                    break
                u |= set(S)
            if ok:
                found.append(quad)
    return z, pts, found

def interp_matrix(xs_idx, pts, p):
    """Lagrange basis on the points indexed by xs_idx, evaluated at all N points."""
    M = []
    for a in xs_idx:
        xa = pts[a]
        den = 1
        for b in xs_idx:
            if b != a:
                den = den * (xa - pts[b]) % p
        dinv = pow(den, p - 2, p)
        row = []
        for x in range(N):
            num = 1
            for b in xs_idx:
                if b != a:
                    num = num * (pts[x] - pts[b]) % p
            row.append(num * dinv % p)
        M.append(row)
    return M

_MATS = {}

def count_bad(u0, u1, pts, p, agree):
    """Exact number of MCA-bad scalars for RS[N, K] at agreement >= agree."""
    key = (p, tuple(pts))
    if key not in _MATS:
        _MATS[key] = {B: interp_matrix(B, pts, p) for B in itertools.combinations(range(N), K)}
    mats = _MATS[key]
    bad = set()
    for B, M in mats.items():
        P0 = [sum(u0[a] * M[i][x] for i, a in enumerate(B)) % p for x in range(N)]
        P1 = [sum(u1[a] * M[i][x] for i, a in enumerate(B)) % p for x in range(N)]
        Bs = set(B)
        both = 0
        cand = {}
        for x in range(N):
            if x in Bs:
                continue
            a = (P0[x] - u0[x]) % p
            b = (P1[x] - u1[x]) % p
            if a == 0 and b == 0:
                both += 1
            elif b != 0:
                g = (-a) * pow(b, p - 2, p) % p
                cand[g] = cand.get(g, 0) + 1
        for g, c in cand.items():
            if K + both + c >= agree:
                bad.add(g)
    return len(bad)

def build_pair(quad, pts, p):
    L = [locator([pts[i] for i in S], p) for S in quad]
    # L2 = alpha L0 + beta L1, L3 = gamma L0 + delta L1 (monic: alpha + beta = 1)
    def coeffs(target):
        for a in range(p):
            b = (1 - a) % p
            if all((a * L[0][i] + b * L[1][i] - target[i]) % p == 0 for i in range(4)):
                return a, b
        raise ValueError
    alpha, beta = coeffs(L[2])
    gamma, delta = coeffs(L[3])
    f = [[0],
         polymul(L[2], L[3], p),
         [beta * c % p for c in polymul(L[1], L[3], p)],
         [delta * c % p for c in polymul(L[1], L[2], p)]]
    owner = {}
    for l, S in enumerate(quad):
        for x in S:
            owner[x] = l
    holes = [x for x in range(N) if x not in owner]
    vals = [[ev(fi, pts[x], p) for fi in f] for x in range(N)]
    # structure checks: exact 3+1 on fibers, all distinct at holes
    for x in range(N):
        v = vals[x]
        if x in owner:
            l = owner[x]
            others = {v[i] for i in range(4) if i != l}
            assert len(others) == 1 and v[l] not in others, "fiber site is not 3+1"
        else:
            assert len(set(v)) == 4, "hole values not distinct"
    # FourHeadWitness received pair with one affine separation parameter t
    for t in range(1, p):
        u0, u1, labels = [0] * N, [0] * N, []
        for x in range(N):
            xx = pts[x]
            if x in owner:
                w = vals[x][(owner[x] + 1) % 4]
                u0[x], u1[x] = xx * w % p, w
                labels.append((-xx) % p)
            else:
                tau = next(c for c in range(p) if c not in vals[x])
                u0[x], u1[x] = (xx * tau - t) % p, tau
                for v in set(vals[x]):
                    labels.append((-xx + t * pow((tau - v) % p, p - 2, p)) % p)
        if len(set(labels)) == len(labels):
            return f, holes, u0, u1, len(labels), (alpha, beta, gamma, delta)
    raise ValueError("no separating parameter")

def main():
    rows = []
    for p in primes_1mod(N, PMAX):
        z, pts, found = four_fiber_pencils(p)
        rows.append((p, len(found)))
        msg = f"p={p}: {len(found)} four-fiber degree-3 pencils on mu_16"
        if found and p > (N + 12) ** 2:
            quad = found[0]
            f, holes, u0, u1, nlab, coef = build_pair(quad, pts, p)
            b6 = count_bad(u0, u1, pts, p, N - (H + 2))
            b5 = count_bad(u0, u1, pts, p, N - (H + 1))
            msg += (f"; fibers {quad}, holes {holes}, planned labels {nlab}; exact bad count "
                    f"at e={H+2}: {b6} (n+12 = {N+12}); at e={H+1}: {b5}")
            assert nlab == N + 12 and b6 >= N + 12, "four-hole stratum failed"
        print(msg, flush=True)
    print("primes with four-fiber pencils:", [p for p, c in rows if c])

if __name__ == "__main__":
    main()
