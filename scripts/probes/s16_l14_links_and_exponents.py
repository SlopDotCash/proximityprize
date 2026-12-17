#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 14 -- two cheap kill-tests (standard library only).

PART T (trickling-down / local-to-global on a Cayley complex).
  Oppenheim's trickling-down theorem bounds the second eigenvalue of the 1-skeleton of a
  2-dimensional complex by mu/(1-mu) when every vertex link is connected with second
  eigenvalue <= mu < 1/2.  It is a non-Fourier route to expansion, so we test it on the clique
  complex of Cay(F_p, S), S = mu_n * {1..L} (the prime-field Kopparty-Tamo generating set).
  The link of 0 is the graph on S with s ~ s' iff s - s' in S.  Edges inside one ray
  {h*g : g <= L} are trivial (h*g - h*g' = h*(g-g')); the link is connected only through
  cross-ray edges, i.e. relations h*g - h'*g' = h''*g'' with h != h'.  We count them and the
  number of connected components of the link along a p-sweep.

PART M (integer versus real moment exponent; cf. "continuous moment balancing" in
  arXiv 2612.18599).  For exact data the norms (sum_{a != 0} |eta_a|^{2s})^{1/2s} decrease
  monotonically to M as s grows, so there is nothing to balance; a trade-off in the exponent
  exists only when the moment is replaced by a model bound.  We therefore compare integer and
  real r in the Wick model bound
      B(r) = (p * (2r-1)!! * n^r)^{1/2r}
  at production size n = 2^30, p = 2^158 .. 2^256, with (2r-1)!! continued by Gamma.
"""
import math
import sys



def is_prime(N):
    if N < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if N % q == 0:
            return N == q
    d, s = N - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, N)
        if x in (1, N - 1):
            continue
        for _ in range(s - 1):
            x = x * x % N
            if x == N - 1:
                break
        else:
            return False
    return True


def first_prime(n, lo):
    p = lo - lo % n + 1
    while p <= lo or not is_prime(p):
        p += n
    return p


def subgroup(n, p):
    for c in range(2, p):
        z = pow(c, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            break
    H, x = [], 1
    for _ in range(n):
        H.append(x)
        x = x * z % p
    return H


def part_t():
    print("T: n L p beta | |S| trivial(same-ray) link edges | cross-ray link edges | link components (rays = n)")
    for n in (8, 16, 32):
        for L in (1, 2, 4):
            for beta in (2.0, 2.5, 3.0, 3.5, 4.0, 5.0):
                p = first_prime(n, int(round(n ** beta)))
                H = subgroup(n, p)
                S = {}
                for hi, h in enumerate(H):
                    for g in range(1, L + 1):
                        S.setdefault(h * g % p, hi)       # ray index of each element
                elems = list(S)
                idx = {s: i for i, s in enumerate(elems)}
                parent = list(range(len(elems)))

                def find(x):
                    while parent[x] != x:
                        parent[x] = parent[parent[x]]
                        x = parent[x]
                    return x

                same = cross = 0
                for s in elems:
                    for t in elems:
                        if s != t and (s - t) % p in S:
                            if S[s] == S[t]:
                                same += 1
                            else:
                                cross += 1
                            a, b = find(idx[s]), find(idx[t])
                            if a != b:
                                parent[a] = b
                comps = len({find(i) for i in range(len(elems))})
                print(f"  {n:3d} {L} {p:9d} {math.log(p)/math.log(n):4.2f} | {len(elems):4d} {same//2:6d} | {cross//2:6d} | {comps}")


def part_m():
    print("M: Wick model B(r) = (p (2r-1)!! n^r)^(1/2r), n = 2^30: log2 p | best integer r | best real r | B_int/B_real - 1")
    n = 2.0 ** 30
    for lp in (158, 192, 224, 256):
        def logB(r):
            # (2r-1)!! = 2^r Gamma(r + 1/2) / sqrt(pi)
            lg = r * math.log(2) + math.lgamma(r + 0.5) - 0.5 * math.log(math.pi)
            return (lp * math.log(2) + lg + r * math.log(n)) / (2 * r)
        ri = min(range(1, 2000), key=logB)
        lo, hi = 1.0, 2000.0
        for _ in range(200):                      # golden-section style ternary search (log B is unimodal)
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            if logB(a) < logB(b):
                hi = b
            else:
                lo = a
        rr = (lo + hi) / 2
        print(f"  {lp} | r={ri} | r={rr:.3f} | {math.exp(logB(ri) - logB(rr)) - 1:.3e}"
              f" | B/sqrt(n ln p) = {math.exp(logB(ri)) / math.sqrt(n * lp * math.log(2)):.4f}")


if __name__ == "__main__":
    part_t()
    part_m()
    sys.exit(0)
