#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 17: census of accident primes for the odd-window power-sum system.

System S(n, m, z), n a power of two, z = m - 1.  Over F_p with p = 1 mod n fix x of order n.
A folded vector d in {-2..2}^(n/2) stands for beta_d = sum_i d_i x^i (x^(n/2) = -1).  The prime
p is an ACCIDENT PRIME of weight 2m if some nonzero d with l1-norm at most 2m has

        beta_d(x^j) = 0 in F_p   for j = 1, 3, ..., 2z - 1.

In characteristic zero no such d exists (the powers x^i, i < n/2, are a Q-basis), so every
solution is an accident.  Three regimes are known:

  * l1(d) <= 2z: impossible in every characteristic > 2z (odd Newton identities; Lean:
    Frontier/_S16L17OddNewtonAccidentFree.lean).  So weight 2m = 2z + 2 is the first weight at
    which accidents can exist; this is the weight scanned here.
  * p^z > E^(n/4), E = sum d_i^2 <= 4m: impossible (Parseval + AM-GM norm ceiling, in tree).
    So scanning all p <= (4m)^(n/(4z)) is a COMPLETE census.
  * in between: only the counting heuristic (#configurations / p^z) is available.

Method: write d = phi - phi' with phi, phi' in {-1,0,1}^(n/2) of l1-norm m.  Then d is a
solution iff phi and phi' have the same key (beta_phi(x^j))_j.  So p is an accident prime iff
two distinct phi collide.  One x suffices (another choice permutes the phi).

Needs numpy.  Usage:  python3 s16_l17_odd_window_census.py [--quick]
"""
import itertools
import math
import sys
import time
from multiprocessing import Pool

import numpy as np

QUICK = "--quick" in sys.argv
WORKERS = 6

G = {}


def primes_1_mod(n, bound):
    """All primes p = 1 mod n with p <= bound (sieve on the progression)."""
    kmax = (bound - 1) // n
    alive = np.ones(kmax + 1, dtype=bool)
    alive[0] = False
    lim = math.isqrt(bound) + 1
    sv = np.ones(lim + 1, dtype=bool)
    sv[:2] = False
    for i in range(2, math.isqrt(lim) + 1):
        if sv[i]:
            sv[i * i::i] = False
    for q in np.nonzero(sv)[0]:
        q = int(q)
        if n % q == 0:
            continue
        k0 = (-pow(n, -1, q)) % q
        if n * k0 + 1 == q:
            k0 += q
        alive[k0::q] = False
    return [int(k) * n + 1 for k in np.nonzero(alive)[0]]


def build_phi(n, m):
    """All phi in {-1,0,1}^(n/2) with l1-norm m, as (index, sign) arrays."""
    h = n // 2
    combos = np.array(list(itertools.combinations(range(h), m)), dtype=np.int32)
    signs = np.array(list(itertools.product((1, -1), repeat=m)), dtype=np.int8)
    idx = np.repeat(combos, len(signs), axis=0)
    sgn = np.tile(signs, (len(combos), 1))
    return idx, sgn


def root_of_order(n, p):
    for a in range(2, p):
        x = pow(a, (p - 1) // n, p)
        if pow(x, n // 2, p) == p - 1:
            return x
    raise RuntimeError("no root")


def keys_for(p):
    n, z = G["n"], G["z"]
    idx, sgn = G["idx"], G["sgn"]
    h = n // 2
    x = root_of_order(n, p)
    ks = []
    for j in range(1, 2 * z, 2):
        xj = pow(x, j, p)
        pw = np.empty(h, dtype=np.int64)
        v = 1
        for i in range(h):
            pw[i] = v
            v = v * xj % p
        acc = np.zeros(len(idx), dtype=np.int64)
        for a in range(idx.shape[1]):
            acc += sgn[:, a] * pw[idx[:, a]]
        ks.append(acc % p)
    return ks


def census_prime(p):
    """Number of unordered pairs of distinct phi with equal key (0 means no accident)."""
    ks = keys_for(p)
    key = ks[0] * p + ks[1] if len(ks) > 1 else ks[0]
    if len(ks) == 2 or p ** len(ks) < 2 ** 62:
        for extra in ks[2:]:
            key = key * p + extra
        key.sort()
        eq = key[1:] == key[:-1]
        if not eq.any():
            return 0
        _, cnt = np.unique(key, return_counts=True)
        return int((cnt * (cnt - 1) // 2).sum())
    order = np.argsort(key, kind="stable")
    sk = key[order]
    eq = sk[1:] == sk[:-1]
    if not eq.any():
        return 0
    dup = np.zeros(len(sk), dtype=bool)
    dup[1:] |= eq
    dup[:-1] |= eq
    sel = order[dup]
    groups = {}
    for t in zip(*(k[sel].tolist() for k in ks)):
        groups[t] = groups.get(t, 0) + 1
    return sum(c * (c - 1) // 2 for c in groups.values())


def witness(p):
    """One explicit accident d = phi - phi' at the prime p."""
    n = G["n"]
    idx, sgn = G["idx"], G["sgn"]
    ks = keys_for(p)
    seen = {}
    for r, t in enumerate(zip(*(k.tolist() for k in ks))):
        if t in seen:
            d = [0] * (n // 2)
            for a in range(idx.shape[1]):
                d[int(idx[r, a])] += int(sgn[r, a])
                d[int(idx[seen[t], a])] -= int(sgn[seen[t], a])
            x = root_of_order(n, p)
            for j in range(1, 2 * G["z"], 2):
                assert sum(c * pow(x, i * j, p) for i, c in enumerate(d)) % p == 0
            return x, {i: c for i, c in enumerate(d) if c}
        seen[t] = r
    return None


def run(n, m, bound=None, workers=WORKERS):
    z = m - 1
    ceiling = int((4 * m) ** (n / (4 * z))) + 1
    complete = bound is None or bound >= ceiling
    if bound is None:
        bound = ceiling
    idx, sgn = build_phi(n, m)
    G.update(n=n, m=m, z=z, idx=idx, sgn=sgn)
    nphi = len(idx)
    primes = primes_1_mod(n, bound)
    # each accident d (up to the n rotations) splits as phi - phi' in at most C(2m, m) ordered ways
    scale = (nphi * nphi / (n * math.comb(2 * m, m))) ** (1.0 / z)
    print(f"\n== S(n={n}, m={m}, z={z}): weight {2*m}, frequencies 1,3,..,{2*z-1}")
    print(f"   phi vectors: {nphi}   primes = 1 mod {n} up to {bound}: {len(primes)}")
    print(f"   norm ceiling (4m)^(n/(4z)) = {ceiling - 1}   census complete to the ceiling: {complete}")
    print(f"   counting scale (one expected accident orbit per prime): p ~ {scale:.0f}")
    t0 = time.time()
    with Pool(workers) as pool:
        res = pool.map(census_prime, primes, chunksize=max(1, len(primes) // (workers * 40)))
    acc = [(p, c) for p, c in zip(primes, res) if c]
    print(f"   accident primes: {len(acc)}   (scan time {time.time()-t0:.0f}s)")
    if acc:
        print(f"   first: {[p for p, _ in acc[:12]]}")
        print(f"   last : {[p for p, _ in acc[-8:]]}")
        pstar = acc[-1][0]
        print(f"   last accident prime P* = {pstar};  log P*/log ceiling = "
              f"{math.log(pstar)/math.log(ceiling-1):.3f};  P*/counting scale = {pstar/scale:.2f}")
        x, d = witness(pstar)
        print(f"   witness at P*: x = {x}, d (exponent: coefficient) = {d}")
        lo = n
        while lo < bound:
            hi = lo * 4
            tot = sum(1 for p in primes if lo < p <= hi)
            hit = sum(1 for p, _ in acc if lo < p <= hi)
            heur = sum(1 - math.exp(-(scale / p) ** z) for p in primes if lo < p <= hi)
            if tot:
                print(f"     primes in ({lo}, {hi}]: {tot:>7}  accident primes: {hit:>5}"
                      f"  Poisson model: {heur:8.2f}")
            lo = hi
    sys.stdout.flush()


def main():
    run(16, 3)
    run(32, 3)
    run(32, 4)
    if QUICK:
        run(64, 3, 2_000_000)
        return
    run(64, 3)
    run(64, 4)
    run(128, 3, 200_000_000)
    run(128, 4, 1_000_000, workers=4)


if __name__ == "__main__":
    main()
