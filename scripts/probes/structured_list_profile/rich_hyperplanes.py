#!/usr/bin/env python3
"""Exhaustive enumeration of 'rich' hyperplanes for agreement k+1 (r = 1) lists on mu_s.

A received word (mod the code) <-> a nonzero functional Phi on F[X]_{<=e}, e = N-1, N = s-k.
Raw count  c(Phi) = #{T subset mu_s : |T| = e, Phi(Z_T) = 0}  >=  list size at agreement k+1
(each list member with error support of size exactly e gives one T; smaller supports give several).

Recursion (degree d, point set Omega):  if c(H) >= rho then some y in Omega lies in at least
ceil(d*rho/|Omega|) of the counted d-subsets; either H = ev_y, or H restricted to (X-y)F[X]_{<=d-1}
is (X-y)H' with H' rich at degree d-1 on Omega - {y}.  The hyperplanes containing (X-y)ker(H')
form the pencil psi'' + lam*ev_y, psi''_j = sum_{i<j} psi'_i y^{j-1-i}; the subsets R not containing
y determine lam_R = -psi''(Z_R)/Z_R(y).  Base: degree 1, the hyperplanes with a point are ev_x.
All arithmetic is exact modulo a large prime (default P1 ~ 2^158).
"""
import sys, time
from itertools import combinations
from collections import defaultdict
from math import comb, ceil
from smallq import Field, P1, P2

class Rich:
    def __init__(self, s, e, p=P1):
        self.F = Field(p, s)
        self.p = p
        self.s = s
        self.e = e
        self.pts = self.F.pts
        self.coef = {}   # mask -> coefficient tuple of Z_R (low->high), |R| <= e
        for d in range(0, e + 1):
            for R in combinations(range(s), d):
                m = 0
                for j in R:
                    m |= 1 << j
                self.coef[m] = tuple(self.F.locator(R))
        self.memo = {}
        self.ypow = [[pow(self.pts[y], i, p) for i in range(e + 2)] for y in range(s)]

    def norm(self, v):
        p = self.p
        for x in v:
            if x % p:
                inv = pow(x, p - 2, p)
                return tuple(y * inv % p for y in v)
        return None

    def thresholds(self, rho):
        # threshold at degree d (Omega size s-(e-d)), from the top threshold rho at degree e
        th = {self.e: rho}
        for d in range(self.e, 1, -1):
            om = self.s - (self.e - d)
            th[d - 1] = -(-(d * th[d]) // om)
        return th

    def rich(self, omega, d, th):
        key = (omega, d)
        if key in self.memo:
            return self.memo[key]
        p = self.p
        rho = th[d]
        elems = [j for j in range(self.s) if omega >> j & 1]
        res = {}
        if d == 1:
            if rho <= 1:
                for x in elems:
                    res[self.norm(tuple(self.ypow[x][:2]))] = 1
            self.memo[key] = res
            return res
        m = len(elems)
        evcount = comb(m - 1, d - 1)
        for y in elems:
            if evcount >= rho:
                v = self.norm(tuple(self.ypow[y][:d + 1]))
                res[v] = evcount
        for y in elems:
            sub = omega & ~(1 << y)
            subrich = self.rich(sub, d - 1, th)
            if not subrich:
                continue
            others = [j for j in elems if j != y]
            Rs = []
            for R in combinations(others, d):
                mm = 0
                for j in R:
                    mm |= 1 << j
                Rs.append(self.coef[mm])
            yp = self.ypow[y]
            Zy = []
            for c in Rs:
                Zy.append(sum(c[i] * yp[i] for i in range(d + 1)) % p)
            Zyinv = [pow(z, p - 2, p) for z in Zy]
            for psi1, c1 in subrich.items():
                # psi'' on F[X]_{<=d}
                pp = [0] * (d + 1)
                for j in range(1, d + 1):
                    acc = 0
                    for i in range(j):
                        acc += psi1[i] * yp[j - 1 - i]
                    pp[j] = acc % p
                hist = defaultdict(int)
                for c, zi in zip(Rs, Zyinv):
                    a = 0
                    for i in range(1, d + 1):
                        a += pp[i] * c[i]
                    lam = (-a * zi) % p
                    hist[lam] += 1
                for lam, cnt in hist.items():
                    tot = c1 + cnt
                    if tot >= rho:
                        H = [(pp[i] + lam * yp[i]) % p for i in range(d + 1)]
                        v = self.norm(tuple(H))
                        if v is not None:
                            res[v] = tot
        self.memo[key] = res
        return res

    def top(self, rho):
        th = self.thresholds(rho)
        full = (1 << self.s) - 1
        # top level: by rotation symmetry the high-degree point can be taken to be index 0
        p = self.p
        d = self.e
        res = {}
        evc = comb(self.s - 1, d - 1)
        if evc >= rho:
            res[self.norm(tuple(self.ypow[0][:d + 1]))] = evc
        y = 0
        sub = full & ~1
        subrich = self.rich(sub, d - 1, th)
        others = list(range(1, self.s))
        Rs = []
        for R in combinations(others, d):
            mm = 0
            for j in R:
                mm |= 1 << j
            Rs.append(self.coef[mm])
        yp = self.ypow[y]
        Zyinv = [pow(sum(c[i] * yp[i] for i in range(d + 1)) % p, p - 2, p) for c in Rs]
        for psi1, c1 in subrich.items():
            pp = [0] * (d + 1)
            for j in range(1, d + 1):
                pp[j] = sum(psi1[i] * yp[j - 1 - i] for i in range(j)) % p
            hist = defaultdict(int)
            for c, zi in zip(Rs, Zyinv):
                a = sum(pp[i] * c[i] for i in range(1, d + 1))
                hist[(-a * zi) % p] += 1
            for lam, cnt in hist.items():
                if c1 + cnt >= rho:
                    H = [(pp[i] + lam * yp[i]) % p for i in range(d + 1)]
                    res[self.norm(tuple(H))] = c1 + cnt
        return res, th

    def true_list(self, phi):
        """distinct error vectors of weight <= e with syndrome-functional phi:
        count T (|T| <= e) with Phi(X^j Z_T) = 0 for j < N-|T| and T minimal (no proper subset works)."""
        p = self.p
        N = self.e + 1
        good = set()
        for d in range(0, self.e + 1):
            for R in combinations(range(self.s), d):
                mm = 0
                for j in R:
                    mm |= 1 << j
                c = self.coef[mm]
                ok = True
                for j in range(N - d):
                    # Phi(X^j Z_R): coefficient vector shifted by j
                    if sum(phi[i + j] * c[i] for i in range(d + 1)) % p:
                        ok = False
                        break
                if ok:
                    good.add(mm)
        minimal = [m for m in good if not any((m & ~(1 << j)) in good for j in range(self.s) if m >> j & 1)]
        return len(minimal), minimal

def run(s, k, rho, p=P1):
    t0 = time.time()
    N = s - k
    e = N - 1
    R = Rich(s, e, p)
    res, th = R.top(rho)
    print(f"s={s} k={k} (e={e}) rho={rho} thresholds {th}; rich top hyperplanes found: {len(res)}  [{time.time()-t0:.1f}s]")
    out = []
    for phi, cnt in sorted(res.items(), key=lambda kv: -kv[1]):
        L, mins = R.true_list(phi)
        supp = sorted(set(bin(m).count('1') for m in mins))
        out.append((cnt, L, phi, supp))
    out.sort(key=lambda x: -x[1])
    for cnt, L, phi, supp in out[:12]:
        nz = [i for i, x in enumerate(phi) if x]
        print(f"   raw {cnt}  list {L}  support sizes {supp}  Phi nonzero coords {nz}")
    print(f"   max true list among rich: {max([o[1] for o in out] + [0])}")
    sys.stdout.flush()
    return out

if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: rich_hyperplanes.py [small|16-8|16-4|16-2]")
    which = sys.argv[1] if len(sys.argv) > 1 else "small"
    if which not in ("small", "16-8", "16-4", "16-2"):
        sys.exit(f"unknown mode {which!r}: expected small, 16-8, 16-4, or 16-2")
    if which == "small":
        run(8, 4, 7)     # s=8 rate 1/2, AK = 7: find all with raw >= 7
        run(8, 2, 7)     # s=8 k=2 (rate 1/4), t=3
    elif which == "16-8":
        run(16, 8, 716)
    elif which == "16-4":
        run(16, 4, 274)
    elif which == "16-2":
        run(16, 2, 36)
