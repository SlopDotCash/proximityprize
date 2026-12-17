#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 17.  Power-sum fibres on 2-power roots of unity:
exact characteristic-zero structure, and the exact set of accident primes.

Part A (characteristic 0, exact integer arithmetic in Z[x]/(x^(n/2)+1)).
  For every w-subset S of mu_n and every window t, the fibre
      {S' : |S'| = w, p_j(S') = p_j(S) for 1 <= j <= t}
  is compared with the torsion-coset prediction  C(P, Fu):
  with 2^k <= t < 2^(k+1) and cosets of mu_{2^(k+1)}, P = number of cosets on which S
  is pure (full or empty), Fu = number of full ones.  (Lean:
  Frontier/_S16L17PsumFiberTorsionCoset.lean proves the upper bound side.)

Part B (accident primes, exact).
  A prime p = 1 mod n has a *window-1 accident at exchange weight v* if two sets
  S, S' of n-th roots of unity in F_p with |S \\ S'| = |S' \\ S| <= v have p_1(S) = p_1(S')
  although p_1(S) != p_1(S') over C.  Equivalently p | N(beta_d) for a nonzero folded vector
  d in {-2..2}^(n/2) with ||d||_1 even and <= 2v, beta_d = sum d_e zeta^e.
  We compute every such norm exactly and factor it, giving the exact last accident prime
  P*(n, v), and compare with the Parseval/AM-GM ceiling (4v)^(n/4) (the only provable
  accident-free threshold) and with a brute-force F_p check.

Part C (arithmetic only).  The provable accident-free range for p >= 2^158 and p >= 2^255.

Usage: python3 s16_l17_psum_fibre_accidents.py [--quick]
"""
import sys, itertools, math, random
from collections import defaultdict
from math import comb

QUICK = "--quick" in sys.argv

# ---------------------------------------------------------------- exact arithmetic

def psum_vec(S, j, n):
    """p_j(S) = sum zeta^(j a) as an integer vector in the power basis of Z[x]/(x^h+1)."""
    h = n // 2
    v = [0] * h
    for a in S:
        e = (j * a) % n
        if e < h:
            v[e] += 1
        else:
            v[e - h] -= 1
    return tuple(v)


def part_a(n, wmax, ts):
    print(f"\n== Part A: characteristic-0 fibres on mu_{n}, w <= {wmax}, windows {ts}")
    for t in ts:
        k = t.bit_length() - 1          # 2^k <= t < 2^(k+1)
        q = 2 ** (k + 1)                # coset size
        ncos = n // q                   # cosets of mu_q = classes of exponents mod n/q
        step = n // q
        bad = 0
        nfib = 0
        maxnz = 0
        maxz = 0
        for w in range(1, wmax + 1):
            fib = defaultdict(list)
            for S in itertools.combinations(range(n), w):
                key = tuple(psum_vec(S, j, n) for j in range(1, t + 1))
                fib[key].append(S)
            for key, mem in fib.items():
                nfib += 1
                S = set(mem[0])
                P = Fu = 0
                for r in range(step):
                    cnt = sum(1 for i in range(q) if (r + i * step) % n in S)
                    if cnt == 0:
                        P += 1
                    elif cnt == q:
                        P += 1
                        Fu += 1
                pred = comb(P, Fu)
                if pred != len(mem):
                    bad += 1
                zero = all(all(c == 0 for c in vec) for vec in key)
                if zero:
                    maxz = max(maxz, len(mem))
                else:
                    maxnz = max(maxnz, len(mem))
        print(f"  t={t} (cosets of mu_{q}): fibres={nfib}  mismatches with C(P,Fu)={bad}"
              f"  max zero-class fibre={maxz}  max nonzero-class fibre={maxnz}")
        assert bad == 0


# ---------------------------------------------------------------- norms

def norm_tower(d):
    """Norm to Q of sum d_e x^e in Z[x]/(x^h+1), h a power of 2 (exact, Python ints)."""
    d = list(d)
    h = len(d)
    while h > 1:
        hh = h // 2
        E = d[0::2]
        O = d[1::2]
        f = [0] * hh

        def addmul(A, B, sign, shift):
            for i, a in enumerate(A):
                if a == 0:
                    continue
                for j2, b in enumerate(B):
                    if b == 0:
                        continue
                    e = i + j2 + shift
                    s = sign
                    while e >= hh:
                        e -= hh
                        s = -s
                    f[e] += s * a * b
        addmul(E, E, 1, 0)
        addmul(O, O, -1, 1)
        d = f
        h = hh
    return d[0]


def is_prime(m):
    if m < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0:
            return m == q
    dd, s = m - 1, 0
    while dd % 2 == 0:
        dd //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, dd, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def rho(m):
    if m % 2 == 0:
        return 2
    while True:
        c = random.randrange(1, m)
        x = y = random.randrange(0, m)
        g = 1
        while g == 1:
            x = (x * x + c) % m
            y = (y * y + c) % m
            y = (y * y + c) % m
            g = math.gcd(abs(x - y), m)
        if g != m:
            return g


_fcache = {}


def factor(m):
    m = abs(m)
    if m in _fcache:
        return _fcache[m]
    out = {}
    m0 = m
    for q in (2, 3, 5, 7, 11, 13):
        while m % q == 0:
            out[q] = out.get(q, 0) + 1
            m //= q
    stack = [m] if m > 1 else []
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        if is_prime(x):
            out[x] = out.get(x, 0) + 1
            continue
        g = rho(x)
        stack.append(g)
        stack.append(x // g)
    _fcache[m0] = out
    return out


def vectors_l1(h, L):
    """All d in {-2..2}^h with d[0] > 0 and ||d||_1 <= L (rotation/sign normalised:
    a negacyclic shift and a global sign bring any nonzero vector to this form)."""
    out = []

    def rec(i, left, cur):
        if i == h:
            out.append(tuple(cur))
            return
        vals = (0, 1, -1, 2, -2) if i > 0 else (1, 2)
        for v in vals:
            if abs(v) <= left:
                cur.append(v)
                rec(i + 1, left - abs(v), cur)
                cur.pop()
    rec(0, L, [])
    return out


def part_b(n, vmax):
    h = n // 2
    print(f"\n== Part B: window-1 accident primes on mu_{n}, exchange weight v <= {vmax}")
    vecs = vectors_l1(h, 2 * vmax)
    by_v = defaultdict(set)          # v -> set of |N|
    nvec = defaultdict(int)
    for d in vecs:
        l1 = sum(abs(x) for x in d)
        if l1 % 2:
            continue
        N = abs(norm_tower(d))
        assert N != 0                # x^h+1 irreducible: nonzero element has nonzero norm
        by_v[l1 // 2].add(N)
        nvec[l1 // 2] += 1
    acc = set()
    res = {}
    for v in range(1, vmax + 1):
        mx = 0
        for N in by_v[v]:
            mx = max(mx, N)
            for q in factor(N):
                if q % n == 1:
                    acc.add(q)
        cum_max = max(max(by_v[u]) if by_v[u] else 0 for u in range(1, v + 1))
        ceiling = (4 * v) ** (n // 4)
        last = max(acc) if acc else None
        res[v] = (len(acc), last, cum_max, ceiling)
        print(f"  v<={v}: normalised vectors (this v)={nvec[v]:>9}  distinct |N|={len(by_v[v]):>7}"
              f"  accident primes so far={len(acc):>6}  last accident prime P*={last}"
              f"  max|N|={cum_max}  AM-GM ceiling (4v)^(n/4)={ceiling}"
              + (f"  log P*/log ceiling={math.log(last)/math.log(ceiling):.3f}" if last else ""))
    return res, acc


def part_b2(n, vmax):
    """Window {1,3}: two forced primes.  p is an accident prime iff some nonzero d (even l1,
    l1 <= 2v) has beta_d(g) = beta_d(g^3) = 0 mod p for an element g of order n."""
    h = n // 2
    print(f"\n== Part B2: window-{{1,3}} accident primes (two forced primes) on mu_{n},"
          f" exchange weight v <= {vmax}")
    gcache = {}

    def gen(q):
        if q not in gcache:
            for a in range(2, q):
                x = pow(a, (q - 1) // n, q)
                if pow(x, n // 2, q) == q - 1:
                    gcache[q] = x
                    break
        return gcache[q]
    best = defaultdict(int)
    cnt = defaultdict(set)
    for d in vectors_l1(h, 2 * vmax):
        l1 = sum(abs(x) for x in d)
        if l1 % 2:
            continue
        v = l1 // 2
        for q, e in factor(norm_tower(d)).items():
            if e < 2 or q % n != 1:
                continue
            g = gen(q)
            for kk in range(1, n, 2):
                x = pow(g, kk, q)
                if sum(c * pow(x, i, q) for i, c in enumerate(d)) % q:
                    continue
                x3 = pow(x, 3, q)
                if sum(c * pow(x3, i, q) for i, c in enumerate(d)) % q == 0:
                    best[v] = max(best[v], q)
                    cnt[v].add(q)
                    break
    run = 0
    allp = set()
    for v in range(1, vmax + 1):
        run = max(run, best[v])
        allp |= cnt[v]
        ceiling = (4 * v) ** (n // 8)
        print(f"  v<={v}: accident primes so far={len(allp):>5}  last P*={run if run else None}"
              f"  two-prime ceiling (4v)^(n/8)={ceiling}"
              + (f"  log P*/log ceiling={math.log(run)/math.log(ceiling):.3f}" if run else ""))


def brute_check(n, p, v, acc):
    """Independent F_p check: does p admit a window-1 accident at exchange weight <= v?"""
    # element of order n
    g = None
    for a in range(2, p):
        x = pow(a, (p - 1) // n, p)
        if pow(x, n // 2, p) == p - 1:
            g = x
            break
    pw = [pow(g, e, p) for e in range(n)]
    h = n // 2
    found = False
    # signed sums of disjoint supports: sum_{A} g^a - sum_{B} g^b = 0, |A| = |B| = u <= v,
    # not antipodally balanced.  Meet in the middle on u-subsets.
    for u in range(1, v + 1):
        table = defaultdict(list)
        for A in itertools.combinations(range(n), u):
            s = sum(pw[a] for a in A) % p
            table[s].append(A)
        for s, lst in table.items():
            if len(lst) < 2:
                continue
            for A, B in itertools.combinations(lst, 2):
                d = [0] * h
                for a in A:
                    d[a % h] += 1 if a < h else -1
                for b in B:
                    d[b % h] -= 1 if b < h else -1
                if any(d):
                    found = True
                    break
            if found:
                break
        if found:
            break
    return found


def part_c():
    print("\n== Part C: provable accident-free range (Parseval + AM-GM, one forced prime)")
    print("   a nonzero beta in Z[zeta_n] of coefficient energy E lying in z primes above p")
    print("   forces p^z <= E^(n/4); so no accident when E^(n/4) < p^z.")
    for bits in (158, 255):
        print(f"  p >= 2^{bits}:")
        for j in range(4, 13):
            n = 2 ** j
            row = []
            for z in (1, 2, 4):
                # largest integer energy E with E^(n/4) < 2^(z*bits), exactly
                r = n // 4
                T = (1 << (z * bits)) - 1
                lo, hi = 1, 1 << (z * bits // r + 1)
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if mid ** r <= T:
                        lo = mid
                    else:
                        hi = mid - 1
                Emax = lo
                row.append(f"z={z}: E<={Emax}" if Emax < 10 ** 9
                           else f"z={z}: E<2^{Emax.bit_length()}")
            print(f"    level n=2^{j:<2} = {n:<5} " + "   ".join(row))
    print("  at n = 2^30 the exponent n/4 = 2^28: E^(2^28) < p^z needs z > 2^28 log2(E)/bits,")
    for bits in (158, 255):
        z4 = math.ceil(2 ** 28 * 2 / bits)
        print(f"    p ~ 2^{bits}: energy 4 already needs z >= {z4} forced primes"
              f" (a window of that many odd frequencies).")


def main():
    random.seed(1216)
    part_a(16, 16, [1, 2, 3, 4, 7])
    if not QUICK:
        part_a(32, 5, [1, 2, 3])
    res16, acc16 = part_b(16, 8)
    # brute-force cross-check at n = 16
    print("\n  brute-force F_p cross-check on mu_16 (exchange weight <= 4):")
    r4 = part_b_set(16, 4)
    ok = True
    cands = [q for q in range(17, 40000, 16) if is_prime(q)]
    pos = [q for q in cands if q in r4]
    neg = [q for q in cands if q not in r4]
    print(f"    primes = 1 mod 16 below 40000: {len(cands)}; accident primes among them: {len(pos)};"
          f" first accident-free: {neg[:6]}")
    for p in pos[:6] + pos[-4:] + neg[:8] + neg[-4:]:
        b = brute_check(16, p, 4, None)
        pred = p in r4
        ok &= (b == pred)
        print(f"    p={p:<5} brute accident={b!s:<5} norm prediction={pred!s:<5}")
    print("  cross-check agrees:", ok)
    assert ok
    part_b2(16, 8)
    if not QUICK:
        part_b(32, 3)
        part_b2(32, 3)
        part_b(64, 2)
        part_b2(64, 2)
    part_c()


def part_b_set(n, v):
    h = n // 2
    acc = set()
    for d in vectors_l1(h, 2 * v):
        l1 = sum(abs(x) for x in d)
        if l1 % 2:
            continue
        for q in factor(norm_tower(d)):
            if q % n == 1:
                acc.add(q)
    return acc


if __name__ == "__main__":
    main()
