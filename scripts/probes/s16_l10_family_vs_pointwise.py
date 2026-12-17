#!/usr/bin/env python3
"""Lane 10 (swarm 2026-12-16): family/maximal/moment certificates vs the pointwise Gauss-period wall.

Exact-arithmetic-free numerical probe (float64 FFTs; every reported quantity is a max/sum of
|.|-values of exact character sums evaluated in double precision; relative error ~1e-9).

Objects (p prime, n | p-1, g a generator of mu_n, psi = e_p):
  eta_b        = sum_{x in mu_n} e_p(b x)                       (the wall: max_{b != 0} |eta_b|)
  S_{a,b}      = sum_{k<n} e_n(a k) e_p(b g^k)                  (Ebadi-style additively twisted family)
  R(b)         = max_{0<=k<=n} |sum_{j<k} e_p(b g^j)|           (maximal / prefix operator, signed kernel)
  T_c(b)       = sum_{x in mu_n} e_p(b (x + c/x)), c in mu_n    (restricted Kloosterman sums)

Sections:
  [1] wall:      M0 = max_{b!=0}|eta_b|,  M0/sqrt(n ln p)
  [2] moments:   certificate cert_r = (sum_{b!=0}|eta_b|^{2r})^{1/2r} >= M0; Wick ratio
                 W_r = sum_{b!=0}|eta_b|^{2r} / ((p-1)(2r-1)!! n^r); best depth r*; fixed-depth loss
  [3] maximal:   E_b R^2 / n, max R/sqrt(n ln p), exceptional-set counts (a.e. vs worst case)
  [4] twisted:   max_{a,b!=0}|S_{a,b}| / sqrt(n ln(n p))
  [5] L^4-in-a:  (1/n) sum_a |S_{a,b}|^4 == sum_{c in mu_n} |T_c(b)|^2 (identity check) and
                 max |T_c(b)| / sqrt(n ln p) (restricted Kloosterman = same subgroup-sum wall)
  [6] function field bookkeeping: e = ord_{2^k}(q), beta = log Q / log N for Q = q^e
  [7] function field instance: mu_N inside F_{3^e} (N=2^k), max |eta| / sqrt(N ln Q)

Usage: python3 s16_l10_family_vs_pointwise.py   (needs numpy, sympy)
"""
import math
import sys
import numpy as np
from sympy import isprime, primitive_root, Poly, GF
from sympy.abc import t as T_SYM


def prime_1mod(n, lo):
    p = ((lo // n) + 1) * n + 1
    while not isprime(p):
        p += n
    return p


def mu_gen(n, p):
    g = primitive_root(p)
    return pow(g, (p - 1) // n, p)


def etas(n, p, h):
    ind = np.zeros(p, dtype=np.float64)
    x = 1
    for _ in range(n):
        ind[x] = 1.0
        x = x * h % p
    # eta_b = sum_x e(bx/p): numpy ifft has + sign and 1/p factor
    return np.fft.ifft(ind) * p


def logsumexp(v):
    m = v.max()
    return m + math.log(np.exp(v - m).sum())


def section_wall_moments(n, p, eta):
    a = np.abs(eta[1:])
    M0 = a.max()
    out = {"M0": M0, "M0n": M0 / math.sqrt(n * math.log(p))}
    la = np.log(np.maximum(a, 1e-300))
    best = (None, float("inf"))
    rows = []
    for r in range(1, 61):
        lA = logsumexp(2 * r * la)
        cert = math.exp(lA / (2 * r))
        lwick = math.log(p - 1) + math.lgamma(2 * r + 1) - r * math.log(2) - math.lgamma(r + 1) + r * math.log(n)
        W = math.exp(lA - lwick)
        rows.append((r, cert, W))
        if cert < best[1]:
            best = (r, cert)
    out["rows"] = rows
    out["best"] = best
    return out


def section_maximal(n, p, h, eta, chunk=1 << 16):
    pw = np.empty(n, dtype=np.int64)
    x = 1
    for j in range(n):
        pw[j] = x
        x = x * h % p
    Rmax = 0.0
    R2sum = 0.0
    lams = [2, 3, 4, 5, 6]
    excR = {l: 0 for l in lams}
    for b0 in range(1, p, chunk):
        bs = np.arange(b0, min(p, b0 + chunk), dtype=np.int64)
        ph = (bs[:, None] * pw[None, :]) % p
        z = np.exp(2j * np.pi * ph / p)
        cs = np.cumsum(z, axis=1)
        R = np.abs(cs).max(axis=1)
        Rmax = max(Rmax, R.max())
        R2sum += (R * R).sum()
        for l in lams:
            excR[l] += int((R >= l * math.sqrt(n)).sum())
    a = np.abs(eta[1:])
    excE = {l: int((a >= l * math.sqrt(n)).sum()) for l in lams}
    return {"ER2n": R2sum / (p - 1) / n, "Rmax": Rmax, "Rmaxn": Rmax / math.sqrt(n * math.log(p)),
            "excR": excR, "excE": excE}


def section_twisted(n, p, h, chunk=1 << 15, l4_bs=(1, 2, 3, 5, 7)):
    pw = np.empty(n, dtype=np.int64)
    x = 1
    for j in range(n):
        pw[j] = x
        x = x * h % p
    Smax = 0.0
    for b0 in range(1, p, chunk):
        bs = np.arange(b0, min(p, b0 + chunk), dtype=np.int64)
        z = np.exp(2j * np.pi * ((bs[:, None] * pw[None, :]) % p) / p)
        # S_{a,b} = sum_k e_n(ak) z_k  -> n * ifft over k
        S = np.fft.ifft(z, axis=1) * n
        Smax = max(Smax, np.abs(S).max())
    # L^4-in-a identity and restricted Kloosterman sums
    inv = np.array([pow(int(v), p - 2, p) for v in pw], dtype=np.int64)
    l4 = []
    Tmax_all = 0.0
    for b in l4_bs:
        z = np.exp(2j * np.pi * ((b * pw) % p) / p)
        S = np.fft.ifft(z) * n
        lhs = (np.abs(S) ** 4).sum() / n
        rhs = 0.0
        for c in pw:
            ph = (b * (pw + (c * inv) % p)) % p
            Tc = np.exp(2j * np.pi * ph / p).sum()
            rhs += abs(Tc) ** 2
            Tmax_all = max(Tmax_all, abs(Tc))
        l4.append((b, lhs, rhs))
    return {"Smax": Smax, "Smaxn": Smax / math.sqrt(n * math.log(n * p)), "l4": l4,
            "Tmax": Tmax_all, "Tmaxn": Tmax_all / math.sqrt(n * math.log(p))}


def ord_mod(q, N):
    """multiplicative order of odd q modulo N = 2^k (always a power of two)."""
    e, x = 1, q % N
    while x != 1 % N:
        x = x * x % N
        e *= 2
    return e


def section_ff_table():
    lines = []
    for k in (7, 10, 20, 30):
        N = 1 << k
        best = None
        for q in range(3, 20000, 2):
            if not isprime(q):
                continue
            e = ord_mod(q, N)
            beta = e * math.log(q) / (k * math.log(2))
            v = (q * q - 1)
            lte_ok = N <= v * e  # 2^k <= (q^2-1) e  (LTE consequence)
            if not lte_ok:
                lines.append(f"  LTE VIOLATION q={q} k={k}")
            if e >= 2 and (best is None or beta < best[2]):
                best = (q, e, beta)
        sm = [(q, ord_mod(q, N), ord_mod(q, N) * math.log(q) / (k * math.log(2))) for q in (3, 5, 7, 17, 257)]
        lines.append(f"  N=2^{k}: small q (q,e,beta)=" + ", ".join(f"({q},{e},{b:.3g})" for q, e, b in sm))
        lines.append(f"          min beta over primes q<2e4 with e>=2: q={best[0]} e={best[1]} beta={best[2]:.3f}")
    return lines


def ff_instance(q, k):
    """mu_{2^k} in F_{q^e}, e = ord: max_{b!=0}|eta_b| via the q-ary DFT (trace pairing is a
    nondegenerate bilinear form, so the multiset {|eta_b|} equals the multiset of |DFT| values)."""
    N = 1 << k
    e = ord_mod(q, N)
    Q = q ** e
    if Q > 60_000_000:
        return None
    # irreducible monic polynomial of degree e over F_q
    import itertools, random
    rng = random.Random(1)
    while True:
        coeffs = [1] + [rng.randrange(q) for _ in range(e)]
        P = Poly(coeffs, T_SYM, modulus=q)
        if P.is_irreducible:
            break
    f = [c % q for c in coeffs]  # high -> low

    def mul(a, b):
        r = [0] * (2 * e - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    r[i + j] = (r[i + j] + ai * bj) % q
        # reduce, a,b low->high coefficient lists of length e
        for d in range(2 * e - 2, e - 1, -1):
            c = r[d]
            if c:
                r[d] = 0
                for i in range(1, e + 1):
                    r[d - i] = (r[d - i] - c * f[i]) % q
        return r[:e]

    def pw(a, m):
        res = [1] + [0] * (e - 1)
        while m:
            if m & 1:
                res = mul(res, a)
            a = mul(a, a)
            m >>= 1
        return res

    while True:
        y = [rng.randrange(q) for _ in range(e)]
        if not any(y):
            continue
        h = pw(y, (Q - 1) // N)
        if pw(h, N // 2) != [1] + [0] * (e - 1):
            break
    ind = np.zeros((q,) * e, dtype=np.float64)
    x = [1] + [0] * (e - 1)
    for _ in range(N):
        ind[tuple(x)] = 1.0
        x = mul(x, h)
    assert ind.sum() == N
    F = np.abs(np.fft.fftn(ind)).ravel()
    F[0] = 0.0
    M = F.max()
    return {"q": q, "k": k, "e": e, "Q": Q, "beta": math.log(Q) / math.log(N), "M": M,
            "Mn": M / math.sqrt(N * math.log(Q))}


def main():
    configs = [(16, 3), (16, 4), (16, 5), (32, 3), (32, 4), (32, 5), (64, 3), (64, 4)]
    if len(sys.argv) > 1 and sys.argv[1] == "quick":
        configs = [(16, 3), (32, 3)]
    print("# s16_l10 family vs pointwise probe")
    for n, beta in configs:
        p = prime_1mod(n, n ** beta)
        h = mu_gen(n, p)
        eta = etas(n, p, h)
        W = section_wall_moments(n, p, eta)
        print(f"\n== n={n} beta={beta} p={p} (log_n p={math.log(p)/math.log(n):.3f})")
        print(f"[1] M0={W['M0']:.3f}  M0/sqrt(n ln p)={W['M0n']:.4f}  trivial n={n}")
        r_star, c_star = W["best"]
        print(f"[2] best moment certificate depth r*={r_star} cert={c_star:.3f} cert/M0={c_star/W['M0']:.4f} ln p={math.log(p):.2f}")
        for r, cert, Wr in W["rows"]:
            if r in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 60) or r == r_star:
                print(f"    r={r:2d} cert={cert:9.3f} cert/n={cert/n:7.4f} W_r={Wr:.4g}")
        Mx = section_maximal(n, p, h, eta)
        print(f"[3] E_b R^2/n={Mx['ER2n']:.4f}  max R={Mx['Rmax']:.3f} maxR/sqrt(n ln p)={Mx['Rmaxn']:.4f}  maxR/M0={Mx['Rmax']/W['M0']:.4f}")
        print("    #{b: R(b)>=l sqrt n} : " + " ".join(f"l={l}:{v}" for l, v in Mx["excR"].items()))
        print("    #{b:|eta|>=l sqrt n} : " + " ".join(f"l={l}:{v}" for l, v in Mx["excE"].items()))
        if p < 3_000_000:
            Tw = section_twisted(n, p, h)
            print(f"[4] max_(a,b!=0)|S_ab|={Tw['Smax']:.3f}  /sqrt(n ln(np))={Tw['Smaxn']:.4f}  (eta-wall /sqrt(n ln(np))={W['M0']/math.sqrt(n*math.log(n*p)):.4f})")
            for b, lhs, rhs in Tw["l4"]:
                print(f"[5] b={b}: (1/n)sum_a|S|^4={lhs:.6f}  sum_c|T_c|^2={rhs:.6f}  diff={abs(lhs-rhs):.2e}")
            print(f"[5] max_c,b(sampled)|T_c(b)|={Tw['Tmax']:.3f}  /sqrt(n ln p)={Tw['Tmaxn']:.4f}")
    print("\n[6] function-field bookkeeping: mu_{2^k} subset F_{q^e}, e=ord_{2^k}(q), beta=log Q/log N")
    for line in section_ff_table():
        print(line)
    print("\n[7] function-field instances (mu_{2^k} in F_{q^e}):")
    for q, k in [(3, 4), (3, 5), (3, 6), (5, 5), (7, 5), (7, 6), (17, 6), (31, 6), (31, 7), (127, 8)]:
        r = ff_instance(q, k)
        if r is None:
            print(f"  q={q} k={k}: field too large, skipped")
            continue
        print(f"  q={r['q']} N=2^{r['k']} e={r['e']} Q={r['Q']} beta={r['beta']:.3f} max|eta|={r['M']:.3f} /sqrt(N ln Q)={r['Mn']:.4f}")


if __name__ == "__main__":
    main()
