#!/usr/bin/env python3
"""s16_l23_cd_dictionary.py  (swarm 2026-12-16, lane 23)

Exact checks of the dictionary between the affine-line MCA event of a Reed-Solomon code and the
two-row collaborative (interleaved) syndrome decoder of Schmidt-Sidorenko-Bossert.

Setting: F = F_p, distinct points alpha_0..alpha_{n-1}, C = RS[n,k], r = n-k.
  v_i = 1/prod_{j != i}(alpha_i - alpha_j),   s_j(u) = sum_i v_i alpha_i^j u_i   (0 <= j < r).
  H_h(s) = (s_{j+l}), 0 <= j < r-h, 0 <= l <= h   (Hankel, (r-h) x (h+1)).
  lambda_E = coefficient vector of prod_{i in E}(X - alpha_i).

Sections (every check is exact arithmetic mod p; "sampled" checks use a fixed seed):
  [1] u agrees with a codeword off E  <=>  H_{|E|}(s(u)) lambda_E = 0.
  [2] mcaEvent(u0,u1,z) at e errors, straight from the definition (all agreement sets of size
      >= n-e, interpolation)  <=>  exists |E| = e with (H_e(a)+z H_e(b)) lambda_E = 0 and
      H_e(b) lambda_E != 0.
  [3] For an error pair supported on E (|E| = t, no zero column), the stacked matrix
      [H_t(a); H_t(b)] of the collaborative key equation has nullity 1 + dim G, where
      G = {(g0,g1): deg < 2t-r, e0_i g1(alpha_i) = e1_i g0(alpha_i) for i in E}.
  [4] Exact number of column-direction patterns in (P^1)^E on which the stacked system has more
      than one solution, against the closed formula
          sum_{D=0}^{kappa-1} R(D) sum_{c=0}^{kappa-1-D} C(t,c) q^c,   kappa = 2t-r,
          R(0) = q+1,  R(D) = q^{2D+1} - q^{2D-1},
      valid for r/2 < t <= 2r/3 and independent of the evaluation points.
  [5] Explicit witnesses that decoder failure and MCA bad scalars are different events.

Usage: python3 s16_l23_cd_dictionary.py [quick|full]
"""
import sys, itertools, random
from math import comb

random.seed(20261216)

def inv(a, p): return pow(a, p - 2, p)

def subgroup(n, p):
    assert (p - 1) % n == 0
    g = 2
    while True:
        w = pow(g, (p - 1) // n, p)
        if all(pow(w, d, p) != 1 for d in range(1, n)):
            return [pow(w, i, p) for i in range(n)]
        g += 1

def poly_mul_linear(lam, x, p):
    out = [0] * (len(lam) + 1)
    for l, c in enumerate(lam):
        out[l + 1] = (out[l + 1] + c) % p
        out[l] = (out[l] - x * c) % p
    return out

def locator(E, al, p):
    lam = [1]
    for i in E: lam = poly_mul_linear(lam, al[i], p)
    return lam

def multipliers(al, p):
    n = len(al); v = []
    for i in range(n):
        d = 1
        for j in range(n):
            if j != i: d = d * (al[i] - al[j]) % p
        v.append(inv(d, p))
    return v

def syndrome(u, al, v, r, p):
    return [sum(v[i] * pow(al[i], j, p) * u[i] for i in range(len(al))) % p for j in range(r)]

def hank_apply(s, lam, r, p):
    h = len(lam) - 1
    return [sum(lam[l] * s[j + l] for l in range(h + 1)) % p for j in range(r - h)]

def rank_mod(M, p):
    M = [row[:] for row in M]; rk = 0
    rows = len(M); cols = len(M[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if M[i][c]), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = inv(M[rk][c], p)
        for i in range(rk + 1, rows):
            if M[i][c]:
                f = M[i][c] * iv % p
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
        if rk == rows: break
    return rk

def interp_agrees(u, S, al, k, p):
    """is there a polynomial of degree < k agreeing with u on the index set S?"""
    S = list(S)
    if len(S) <= k: return True
    base = S[:k]
    for i in S[k:]:
        val = 0
        for a in base:
            num = den = 1
            for b in base:
                if b != a:
                    num = num * (al[i] - al[b]) % p
                    den = den * (al[a] - al[b]) % p
            val = (val + u[a] * num * inv(den, p)) % p
        if val != u[i] % p: return False
    return True

def eval_poly(c, x, p):
    y = 0
    for a in reversed(c): y = (y * x + a) % p
    return y

# ---------------------------------------------------------------- [1]
def check1(n, k, p, al, trials):
    r = n - k; v = multipliers(al, p); bad = 0; tot = 0; pos = 0
    for _ in range(trials):
        h = random.randint(0, r)
        msg = [random.randrange(p) for _ in range(k)]
        u = [eval_poly(msg, x, p) for x in al]
        for i in random.sample(range(n), random.randint(0, h)): u[i] = random.randrange(p)
        s = syndrome(u, al, v, r, p)
        for E in itertools.combinations(range(n), h):
            lhs = interp_agrees(u, [i for i in range(n) if i not in E], al, k, p)
            rhs = all(x == 0 for x in hank_apply(s, locator(E, al, p), r, p))
            tot += 1; pos += lhs; bad += (lhs != rhs)
    return tot, pos, bad

# ---------------------------------------------------------------- [2]
def mca_bruteforce(u0, u1, z, e, al, k, p):
    n = len(al); fold = [(a + z * b) % p for a, b in zip(u0, u1)]
    for size in range(n - e, n + 1):
        for S in itertools.combinations(range(n), size):
            if interp_agrees(fold, S, al, k, p) and not (interp_agrees(u0, S, al, k, p) and interp_agrees(u1, S, al, k, p)):
                return True
    return False

def mca_pencil(a, b, z, e, al, r, p, locs):
    s = [(x + z * y) % p for x, y in zip(a, b)]
    for lam in locs:
        if all(x == 0 for x in hank_apply(s, lam, r, p)) and any(hank_apply(b, lam, r, p)):
            return True
    return False

def check2(n, k, p, al, trials):
    r = n - k; v = multipliers(al, p); mism = 0; tot = 0; nbad = 0
    for _ in range(trials):
        e = random.randint(0, r - 1)
        t = min(n, e + random.randint(0, 2))
        E = random.sample(range(n), t)
        u0 = [0] * n; u1 = [0] * n
        zs = [random.randrange(p) for _ in range(3)]
        for i in E:                       # planted cancellations so that bad scalars occur
            u1[i] = random.randrange(1, p); u0[i] = (-random.choice(zs) * u1[i]) % p
        m0 = [random.randrange(p) for _ in range(k)]; m1 = [random.randrange(p) for _ in range(k)]
        u0 = [(x + eval_poly(m0, y, p)) % p for x, y in zip(u0, al)]
        u1 = [(x + eval_poly(m1, y, p)) % p for x, y in zip(u1, al)]
        a = syndrome(u0, al, v, r, p); b = syndrome(u1, al, v, r, p)
        locs = [locator(Ep, al, p) for Ep in itertools.combinations(range(n), e)]
        for z in range(p):
            x = mca_bruteforce(u0, u1, z, e, al, k, p); y = mca_pencil(a, b, z, e, al, r, p, locs)
            tot += 1; nbad += x; mism += (x != y)
    return tot, nbad, mism

# ---------------------------------------------------------------- [3], [4]
def stacked_nullity(a, b, t, r, p):
    rows = []
    for j in range(r - t):
        rows.append([a[j + l] for l in range(t + 1)]); rows.append([b[j + l] for l in range(t + 1)])
    if not rows: return t + 1
    return t + 1 - rank_mod(rows, p)

def dimG(e0, e1, E, al, kappa, p):
    if kappa <= 0: return 0
    rows = []
    for idx, i in enumerate(E):
        x = al[i]; pw = [pow(x, d, p) for d in range(kappa)]
        rows.append([(-e1[idx] * c) % p for c in pw] + [(e0[idx] * c) % p for c in pw])
    return 2 * kappa - rank_mod(rows, p)

def synd_of_error(e0, e1, E, al, v, r, p):
    a = [sum(v[i] * pow(al[i], j, p) * e0[x] for x, i in enumerate(E)) % p for j in range(r)]
    b = [sum(v[i] * pow(al[i], j, p) * e1[x] for x, i in enumerate(E)) % p for j in range(r)]
    return a, b

def check3(n, k, p, al, t, trials):
    r = n - k; v = multipliers(al, p); mism = 0; dist = {}
    kappa = 2 * t - r
    for it in range(trials):
        E = sorted(random.sample(range(n), t))
        mode = it % 4
        if mode == 0:      # uniform nonzero columns
            cols = [random.choice([(x, y) for x in range(p) for y in range(p) if x or y]) for _ in E]
        elif mode == 1:    # rank-one
            d = (random.randrange(p), 1); cols = [tuple(c * w % p for c in d) for w in [random.randrange(1, p) for _ in E]]
        else:              # planted polynomial direction, possibly with a few free columns
            deg = max(0, kappa - 1 - (mode - 2))
            g0 = [random.randrange(p) for _ in range(deg + 1)]; g1 = [random.randrange(p) for _ in range(deg + 1)]
            cols = []
            for i in E:
                c = (eval_poly(g0, al[i], p), eval_poly(g1, al[i], p))
                if c == (0, 0): c = (1, 0)
                w = random.randrange(1, p); cols.append((c[0] * w % p, c[1] * w % p))
            for _ in range(mode - 2):
                cols[random.randrange(t)] = (random.randrange(1, p), random.randrange(p))
        e0 = [c[0] for c in cols]; e1 = [c[1] for c in cols]
        a, b = synd_of_error(e0, e1, E, al, v, r, p)
        nu = stacked_nullity(a, b, t, r, p); g = dimG(e0, e1, E, al, kappa, p)
        dist[nu] = dist.get(nu, 0) + 1; mism += (nu != 1 + g)
    return mism, dist

def formula(t, kappa, q):
    tot = 0
    for D in range(kappa):
        R = q + 1 if D == 0 else q ** (2 * D + 1) - q ** (2 * D - 1)
        tot += R * sum(comb(t, c) * q ** c for c in range(kappa - D))
    return tot

def ssb_bound(t, r, q):
    """Schmidt-Sidorenko-Bossert Theorem 6 with l = 2 (probability)."""
    tmax = 2 * r / 3
    return ((q * q - 1 / q) / (q * q - 1)) ** t * q ** (-3 * (tmax - t)) / (q - 1)

def check4(n, k, p, al, t, supports, use_hankel):
    r = n - k; v = multipliers(al, p); kappa = 2 * t - r
    dirs = [(1, z) for z in range(p)] + [(0, 1)]
    out = []
    for E in supports:
        fails = 0
        if use_hankel:
            # syndrome contribution of each (site, direction): precompute
            contrib = [[None] * (p + 1) for _ in E]
            for x, i in enumerate(E):
                base = [v[i] * pow(al[i], j, p) % p for j in range(r)]
                for d, (c0, c1) in enumerate(dirs):
                    contrib[x][d] = ([c0 * y % p for y in base], [c1 * y % p for y in base])
            for pat in itertools.product(range(p + 1), repeat=t):
                a = [0] * r; b = [0] * r
                for x, d in enumerate(pat):
                    ca, cb = contrib[x][d]
                    a = [(s + y) % p for s, y in zip(a, ca)]; b = [(s + y) % p for s, y in zip(b, cb)]
                if stacked_nullity(a, b, t, r, p) > 1: fails += 1
        else:
            for pat in itertools.product(range(p + 1), repeat=t):
                e0 = [dirs[d][0] for d in pat]; e1 = [dirs[d][1] for d in pat]
                if dimG(e0, e1, E, al, kappa, p) > 0: fails += 1
        out.append(fails)
    return out

def rot_reps(n, t):
    seen = set(); reps = []
    for E in itertools.combinations(range(n), t):
        if E in seen: continue
        reps.append(E)
        for s in range(n): seen.add(tuple(sorted((i + s) % n for i in E)))
    return reps

# ---------------------------------------------------------------- [5]
def labels_affine(a, b, e, al, r, p):
    n = len(al); locs = [locator(Ep, al, p) for Ep in itertools.combinations(range(n), e)]
    return [z for z in range(p) if mca_pencil(a, b, z, e, al, r, p, locs)]

def witnesses(p):
    n, k, e, t = 8, 2, 3, 4; r = n - k
    al = subgroup(n, p); v = multipliers(al, p)
    print(f"[5] witnesses on mu_8 in F_{p}, k=2, r=6, e=3, t=4 (bad scalars counted in the affine chart given)")
    E = [0, 1, 2, 3]
    # (i) rank-one burst error: maximal decoder ambiguity, at most 2 bad scalars
    e1 = [1, 2, 3, 4]; e0 = [(5 * x) % p for x in e1]
    a, b = synd_of_error(e0, e1, E, al, v, r, p)
    print("  (i) rank-one error on E={0,1,2,3}: stacked nullity", stacked_nullity(a, b, t, r, p),
          " bad scalars at e=3:", labels_affine(a, b, e, al, r, p))
    # (ii) generic burst error: decoder system has a unique solution, the head still gives e+1 bad scalars
    e1 = [1, 1, 1, 1]; e0 = [(p - z) % p for z in (2, 3, 5, 7)]
    a, b = synd_of_error(e0, e1, E, al, v, r, p)
    print("  (ii) error with cancellation scalars 2,3,5,7 on E={0,1,2,3}: stacked nullity", stacked_nullity(a, b, t, r, p),
          " dim G", dimG(e0, e1, E, al, 2 * t - r, p), " bad scalars at e=3:", labels_affine(a, b, e, al, r, p))
    # (iii) Moebius direction map: rank failure
    w = [1, 2, 5, 11]                  # column multipliers that are not the values of a constant
    e1 = [(al[i] + 3) * w[x] % p for x, i in enumerate(E)]; e0 = [(-(al[i] + 1)) * w[x] % p for x, i in enumerate(E)]
    a, b = synd_of_error(e0, e1, E, al, v, r, p)
    print("  (iii) column directions (-(x+1) : x+3) with multipliers 1,2,5,11, i.e. cancellation scalars (x+1)/(x+3), on E={0,1,2,3}: stacked nullity", stacked_nullity(a, b, t, r, p),
          " dim G", dimG(e0, e1, E, al, 2 * t - r, p), " bad scalars at e=3:", labels_affine(a, b, e, al, r, p))
    # (iv) two disjoint heads: u = (c0,c1) on E, (c0',c1') on the complement
    m = [[random.randrange(p) for _ in range(k)] for _ in range(4)]
    u0 = [eval_poly(m[0], al[i], p) if i < 4 else eval_poly(m[1], al[i], p) for i in range(n)]
    u1 = [eval_poly(m[2], al[i], p) if i < 4 else eval_poly(m[3], al[i], p) for i in range(n)]
    a = syndrome(u0, al, v, r, p); b = syndrome(u1, al, v, r, p)
    labs = labels_affine(a, b, e, al, r, p)
    chk = all(mca_bruteforce(u0, u1, z, e, al, k, p) == (z in labs) for z in range(p))
    print("  (iv) two heads with disjoint cores {0..3},{4..7}: stacked nullity", stacked_nullity(a, b, t, r, p),
          " bad scalars at e=3:", len(labs), labs, " definition check:", chk)

def main():
    full = len(sys.argv) > 1 and sys.argv[1] == "full"
    cells = [(8, 4, 17), (8, 2, 17), (8, 3, 41), (16, 8, 17), (8, 4, 73)]
    print("[1] syndrome-span <=> locator recurrence")
    for n, k, p in cells:
        for name, al in (("mu", subgroup(n, p)), ("ap", list(range(1, n + 1)))):
            if n == 16 and name == "ap": al = list(range(1, 17))
            tot, pos, bad = check1(n, k, p, al, 6 if n == 16 else 40)
            print(f"  n={n} k={k} p={p} dom={name}: {tot} (word,support) tests, {pos} positive, mismatches {bad}")
    print("[2] mcaEvent from the definition <=> split locator in the pencil kernel, not in ker H(b)")
    for n, k, p in [(8, 4, 17), (8, 2, 17), (8, 5, 41), (8, 3, 73)]:
        for name, al in (("mu", subgroup(n, p)), ("ap", list(range(1, n + 1)))):
            tot, nbad, mism = check2(n, k, p, al, 12 if full else 4)
            print(f"  n={n} k={k} p={p} dom={name}: {tot} (pair,z) tests, {nbad} bad, mismatches {mism}")
    print("[3] nullity of the stacked key-equation matrix = 1 + dim G")
    for n, k, p, t in [(8, 2, 17, 4), (8, 2, 17, 5), (16, 4, 17, 7), (16, 4, 17, 8), (16, 4, 97, 8), (16, 4, 97, 9), (16, 8, 17, 5), (32, 8, 97, 14), (32, 8, 97, 16)]:
        for name, al in (("mu", subgroup(n, p)), ("ap", list(range(1, n + 1)))):
            mism, dist = check3(n, k, p, al, t, 400)
            print(f"  n={n} k={k} r={n-k} t={t} kappa={2*t-(n-k)} p={p} dom={name}: mismatches {mism}, nullity histogram {sorted(dist.items())}")
    print("[4] exact number of ambiguous direction patterns vs closed formula (points-independent for r/2 < t <= 2r/3)")
    jobs = [(8, 3, 17, 3, True), (8, 3, 41, 3, True), (8, 3, 73, 3, True), (8, 2, 17, 4, True), (9, 3, 19, 4, True), (10, 2, 11, 5, True)]
    if full: jobs += [(8, 2, 41, 4, False), (12, 3, 13, 6, False)]
    for n, k, p, t, hk in jobs:
        r = n - k; kappa = 2 * t - r; f = formula(t, kappa, p)
        mu = subgroup(n, p)
        nonmu = sorted(random.sample(range(1, p), n)) if p > n + 1 else None
        reps = rot_reps(n, t)
        heavy = (p + 1) ** t > 10 ** 6
        sup_mu = reps[:2] if heavy else reps
        res_mu = check4(n, k, p, mu, t, sup_mu, hk)
        line = f"  n={n} k={k} r={r} t={t} kappa={kappa} q={p}: formula {f} of {(p+1)**t} patterns (prob {f/(p+1)**t:.3e}; SSB bound {ssb_bound(t, r, p):.3e}); mu_n supports {len(sup_mu)}: counts {sorted(set(res_mu))}"
        if nonmu:
            sups = [tuple(sorted(random.sample(range(n), t))) for _ in range(1 if heavy else 6)]
            res_g = check4(n, k, p, nonmu, t, sups, hk)
            line += f"; random points {nonmu} supports {len(sups)}: counts {sorted(set(res_g))}"
        print(line, flush=True)
    # beyond 2r/3 the system is underdetermined
    n, k, p, t = 8, 2, 17, 5; al = subgroup(n, p); v = multipliers(al, p); r = n - k
    mn = min(stacked_nullity(*synd_of_error([random.randrange(1, p) for _ in range(t)], [random.randrange(p) for _ in range(t)], list(range(t)), al, v, r, p), t, r, p) for _ in range(200))
    print(f"  beyond 2r/3: n=8 k=2 t=5: minimum stacked nullity over 200 random errors = {mn} (>= t+1-2(r-t) = {t+1-2*(r-t)})")
    for p in (17, 41, 73): witnesses(p)

if __name__ == "__main__":
    main()
