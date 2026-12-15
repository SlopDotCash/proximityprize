#!/usr/bin/env python3
"""Point-count profile of the fibre correspondence of characteristic-0 split pencils.

Input: JSON lines from tpc_enum.py (fibres as exponent sets on mu_N, all holding in char 0).
For phi = Z_A / Z_B over C (zeta = exp(2 pi i / N)) compute numerically:
  * cycle types of the local monodromy at every branch value (from roots of the
    Wronskian Z_A' Z_B - Z_A Z_B' and the ramification at infinity),
  * sum over components of (2g - 2) of the normalised off-diagonal correspondence C,
    by Riemann-Hurwitz for C -> P^1 of degree d(d-1),
  * |S| = places over x in {0, inf} or y in {0, inf},
  * P = places of C over mu_N x mu_N (u = x^N = 1, v = y^N = 1),
  * the toric part (graphs of decks y = zeta^r x, y = zeta^r / x: each has chi = 0 and
    exactly N places over mu_N^2) and the non-toric remainder profile
        a' = d - 1 - #toric,  P' = P - N #toric,  chi' = chi(C),
        x = chi' / (N a'),  y = P' / (N a').
  * the in-tree Wronskian bound  P' <= (2/3) N a' + chi'  is checked.
Usage: python3 tpc_profile.py N d file.jsonl
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 4):
    _sys.exit("usage: tpc_profile.py N D FILE")

import json
import sys
from math import gcd

import numpy as np


def locator(N, exps):
    z = np.exp(2j * np.pi / N)
    c = np.array([1.0 + 0j])
    for e in exps:
        c = np.convolve(c, np.array([1.0, -z ** e]))
    return c  # numpy poly: highest degree first


def cluster(vals, tol):
    groups = []
    for v in vals:
        for g in groups:
            if abs(g[0] - v) < tol:
                g[1].append(v)
                break
        else:
            groups.append([v, [v]])
    return [(np.mean(g[1]), len(g[1])) for g in groups]


def profile(N, d, fibres):
    A, B = fibres[0], fibres[1]
    ZA, ZB = locator(N, A), locator(N, B)
    W = np.polysub(np.polymul(np.polyder(ZA), ZB), np.polymul(ZA, np.polyder(ZB)))
    W = np.trim_zeros(np.where(abs(W) < 1e-9, 0, W), 'f')
    diff = np.trim_zeros(np.where(abs(np.polysub(ZA, ZB)) < 1e-9, 0, np.polysub(ZA, ZB)), 'f')
    e_inf = d - (len(diff) - 1)
    roots = np.roots(W) if len(W) > 1 else np.array([])
    ram = cluster(list(roots), 1e-4)  # (point, multiplicity of W) -> e = mult + 1

    def phi(x):
        return np.polyval(ZA, x) / np.polyval(ZB, x)

    # branch data: value -> list of ramification indices (>1) of points over it
    branch = []  # [value, [(point, e)]]
    pts = [(r, m + 1) for r, m in ram]
    if e_inf > 1:
        pts.append((np.inf, e_inf))
    for r, e in pts:
        val = 1.0 + 0j if r is np.inf else phi(r)
        for b in branch:
            if abs(b[0] - val) < 1e-5 * max(1, abs(val)):
                b[1].append((r, e))
                break
        else:
            branch.append([val, [(r, e)]])
    # RH for phi as sanity check
    tot = sum(e - 1 for b in branch for _, e in b[1])
    assert tot == 2 * d - 2, (tot, d)

    def cycles_at(b):
        es = [e for _, e in b[1]]
        return es + [1] * (d - sum(es))

    def orb_pairs(es):
        s = 0
        for i, a in enumerate(es):
            for j, c in enumerate(es):
                if i != j:
                    s += gcd(a, c)
            s += a - 1
        return s

    D = d * (d - 1)
    sum2g2 = -2 * D + sum(D - orb_pairs(cycles_at(b)) for b in branch)

    # ramification index of phi at a finite point x (numerically) and its value
    def index_at(x):
        val = phi(x) if abs(np.polyval(ZB, x)) > 1e-9 else np.inf
        if val is np.inf:
            f = ZB
        else:
            f = np.polysub(ZA, val * ZB)
        e = 1
        g = np.polyder(f)
        while abs(np.polyval(g, x)) < 1e-6 and e < d:
            e += 1
            g = np.polyder(g)
        return e, val

    def fibre_cycles(val):
        # cycle type over val (finite or inf); unramified points have e = 1
        for b in branch:
            if val is not np.inf and abs(b[0] - val) < 1e-5 * max(1, abs(val)):
                return cycles_at(b)
        return [1] * d

    # places over x = x0 for x0 in {0, inf}
    def x_places(x0):
        if x0 == 'inf':
            e0, val = (e_inf, 1.0 + 0j)
        else:
            e0, val = index_at(0.0)
        cyc = list(fibre_cycles(val))
        cyc.remove(e0)
        return sum(gcd(e0, c) for c in cyc) + (e0 - 1), e0, val

    n0, e0, v0 = x_places(0)
    ni, ei, vi = x_places('inf')
    overl = (e0 - 1) + (ei - 1)
    same = abs(v0 - vi) < 1e-7
    if same:
        overl += 2 * gcd(e0, ei)
    S = 2 * (n0 + ni) - overl
    chi = sum2g2 + S

    # places over mu_N^2
    z = np.exp(2j * np.pi / N)
    info = [index_at(z ** k) for k in range(N)]
    P = 0
    for i in range(N):
        for j in range(N):
            ei_, vi_ = info[i]
            ej_, vj_ = info[j]
            same_fib = (vi_ is np.inf and vj_ is np.inf) or (
                vi_ is not np.inf and vj_ is not np.inf and abs(vi_ - vj_) < 1e-7 * max(1, abs(vi_)))
            if not same_fib:
                continue
            P += (ei_ - 1) if i == j else gcd(ei_, ej_)
    return dict(e_inf=e_inf, branch=[sorted(cycles_at(b), reverse=True) for b in branch],
                sum2g2=sum2g2, S=S, chi=chi, P=P)


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: tpc_profile.py N d file.jsonl")
    try:
        N, d = int(sys.argv[1]), int(sys.argv[2])
    except ValueError:
        sys.exit("usage: tpc_profile.py N d file.jsonl")
    if N < 4 or N & (N - 1) or d < 3 or 3 * d > N:
        sys.exit("usage: tpc_profile.py N d file.jsonl")
    try:
        with open(sys.argv[3]) as source:
            records = [json.loads(line) for line in source if line.strip()]
    except (OSError, ValueError) as error:
        sys.exit(f"cannot read {sys.argv[3]}: {error}")
    records = [rec for rec in records
               if isinstance(rec, dict) and rec.get('char0')]
    if not records:
        sys.exit(f"no char0 records in {sys.argv[3]}: nothing to profile")
    for rec in records:
        pr = profile(N, d, rec['fibres'])
        tor = len(rec['rot_decks']) + len(rec['refl_decks'])
        a1 = d - 1 - tor
        P1 = pr['P'] - N * tor
        x = pr['chi'] / (N * a1) if a1 else float('nan')
        y = P1 / (N * a1) if a1 else float('nan')
        cz = (2 / 3) * N * a1 + pr['chi']
        print(f"fibres={rec['fibres']} k={rec['k']} toric={tor} a'={a1} "
              f"branch={pr['branch']} sum(2g-2)={pr['sum2g2']} |S|={pr['S']} chi={pr['chi']} "
              f"P={pr['P']} P'={P1} x={x:.4f} y={y:.4f} CZbound={cz:.2f} ok={P1 <= cz + 1e-9}")


if __name__ == '__main__':
    main()
