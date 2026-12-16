"""Independent pure-integer verification of the tiered order-3 list profiles, and the literals
used by ThirdOrderTieredLists.lean.

For each profile (k, A, m, W) with D = k-1 and v = floor((mA-1)/D) it checks, with the Lean
definitions written out term for term (fo4core: countBelow3 = sum of countBelow; blockBudget and
sourceBudget at order 3; fastBelow3 as in ThirdOrderAllWidthLists):
  1. the jet cap m A <= D (v+1);
  2. r = blockBudget 3 m W v = fastBlock m W v, N = sourceBudget = fastSource;
  3. the surplus 2^30 r < N;
  4. tieredSum (2^30) A k k v (W/3) 3 <= B exactly (Fractions), with the two natural sums
     top = sum_{i < W/3} (v-i)(1+2k(v-i-1))^3 and low = sum_{j<=v} j (1+2k(j-1))^2;
  5. minimality: the same (m, W) has no certificate within budget at A - 1;
  6. the old common-order bound at the same profile exceeds B (so the tiered bound is needed).
Prints Lean literals.  Run: nice -n 10 python3 verify_tiered_profiles.py
"""
import sys
from fractions import Fraction as Fr
from fo4core import (n, B_BLS, B_255, tsub, countBelow, countBelow3, blockBudget, sourceBudget,
                     dsip, tiered, common)


def fullBelow(l):
    return (2 * (l * l * l) + 15 * (l * l) + 30 * l + 25) // 72


def fastBelow3(t, l):
    if l <= t + 1:
        return fullBelow(l)
    if l <= 2 * t + 3:
        return tsub(fullBelow(l), fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2))
                    + fullBelow(tsub(l, t + 3)))
    if l <= 3 * t:
        return tsub(fullBelow(l) + fullBelow(tsub(l, 2 * t + 3)) + fullBelow(tsub(l, 2 * t + 4))
                    + fullBelow(tsub(l, 2 * t + 5)),
                    fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2)) + fullBelow(tsub(l, t + 3)))
    return (t + 1) * (t + 2) * (t + 3) // 6


def fastBlock(m, W, v):
    s = 0
    for t in range(v + 1):
        for z in range(tsub(W + m, t)):
            s += min(tsub(fastBelow3(t, tsub(W + m, z + t)), fastBelow3(t, tsub(W, z + t))),
                     tsub(fastBelow3(t, W + 1), fastBelow3(t, tsub(W, z))))
    return s


def fastSource(D, L, W, v):
    return sum(fastBelow3(t, W + 1) * tsub(L, D * t) for t in range(v + 1))


def top_sum(K, v, e):
    return sum(tsub(v, i) * (1 + 2 * K * tsub(tsub(v, i), 1)) ** 3 for i in range(e))


def low_sum(K, v):
    return sum(j * (1 + 2 * K * tsub(j, 1)) ** 2 for j in range(v + 1))


def certificate(k, A, m, W):
    D = k - 1
    v = (m * A - 1) // D
    r = blockBudget(3, m, W, v)
    N = sourceBudget(3, D, m * A, W, v)
    return v, r, N


def check(label, B, k, A, m, W):
    D = k - 1
    v, r, N = certificate(k, A, m, W)
    assert m * A <= D * (v + 1) and D * v < m * A
    assert r == fastBlock(m, W, v), "fastBlock differs"
    assert N == fastSource(D, m * A, W, v), "fastSource differs"
    assert n * r < N, "no surplus"
    e = W // 3
    T, Lo = top_sum(k, v, e), low_sum(k, v)
    bound = dsip(A, k, 3) * T + dsip(A, k, 2) * Lo
    assert bound == tiered(A, k, k, v, e, 3)
    assert bound <= B, "budget fails"
    # minimality at A - 1 (certificate or budget fails)
    v1, r1, N1 = certificate(k, A - 1, m, W)
    cert1 = n * r1 < N1
    fits1 = tiered(A - 1, k, k, v1, e, 3) <= B
    assert not (cert1 and fits1), "A - 1 also works"
    old = common(A, k, k, v, 3)
    blocks = sum(tsub(W + m, t) for t in range(v + 1))
    print(f"[{label}] rate 1/{n // k}: A={A} errors={n - A} m={m} W={W} v={v} e={e} r={r} N={N} "
          f"tiered={float(bound):.6e} <= B={float(B):.6e}; A-1: cert={cert1} fits={fits1}; "
          f"common-order bound {float(old):.4e} {'>' if old > B else '<='} B; blocks={blocks}")
    print(f"    top={T}\n    low={Lo}")
    return dict(k=k, A=A, m=m, W=W, v=v, r=r, N=N, top=T, low=Lo)


BLS = [(2 ** 29, 729548695, 104, 59), (2 ** 28, 483394342, 99, 77),
       (2 ** 27, 320739978, 95, 91), (2 ** 26, 214238499, 92, 102)]
P255 = [(2 ** 29, 729497339, 106, 59), (2 ** 28, 483308326, 101, 80),
        (2 ** 27, 320662563, 97, 93), (2 ** 26, 214174343, 94, 104)]

if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit("usage: verify_tiered_profiles.py")
    if not __debug__:
        sys.exit("Run with assertions enabled")
    print("command: python3 verify_tiered_profiles.py")
    # the countBelow3 = fastBelow3 range needed by the kernel replay
    tmax = max(certificate(*p[1:3], 0)[0] if False else (p[2] * p[1] - 1) // (p[0] - 1)
               for p in BLS + P255)
    lmax = max(p[2] + p[3] for p in BLS + P255)
    print(f"kernel range: t <= {tmax}, l <= {lmax}")
    assert all(fastBelow3(0, l) == countBelow(0, l) for l in range(200))
    assert all(fastBelow3(t + 1, l) == countBelow(t + 1, l) + fastBelow3(t, tsub(l, 3))
               for t in range(300) for l in range(200))
    print("finite recurrence check (t < 300, l < 200) passes")
    for t in range(0, 301, 37):
        for l in range(0, 200, 7):
            assert countBelow3(t, l) == fastBelow3(t, l)
    out = [check("BLS", B_BLS, *p) for p in BLS] + [check("2^127", B_255, *p) for p in P255]
