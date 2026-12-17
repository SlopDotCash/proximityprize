#!/usr/bin/env python3
"""FB depth-four sector probe (lane depth4-decoder, 2026-09-06).

Exact-integer companion to `ArkLib/Research/ProximityGap/Frontier/_FBDepthFourSectorDischarge.lean`.

The depth-four sector obligation of the maximal-cancellation decoder ladder (G96/G97 form) is

    q * depthFiber(G, 110, 4)  <=  q * cap_4  +  allPairsDepthFiber(G, 110, 4),

with the caps of all depths summing to the Wick budget  W = 219!! * n^110  (n = 2^30).
The Lean file discharges it with the explicit cap

    cap_4 = (2^24 + 1) * n^6 * C(110,4)^2 * 106! * n^106

obtained from the chain  depthFiber <= |Sector_4| (G97 bridge)
                       <= E_4(G) * C(110,4)^2 * 106! * n^106   (G98 canonical decoder)
                       <= (M + 1) * n^6 * (...)                (G87P convolution split)
with  M = max_{c != 0} #{(h, h') in G^2 : h + h' = c} <= 4 * (2^11)^2 = 2^24  (G103F Stepanov
two-relation bound, welded by G87W at production shape).

Part A  re-verifies every production integer inequality exactly (no floats in any assertion).
Part B  is an exact toy census (small n, r) of the identities used in the Lean file — E_4 =
        sum_a quadCount(a)^2, the convolution split, the depth partition of the energy, the
        bridge  depthFiber_4 <= E_4 * envelope — with a cyclotomic norm guard on the prime so
        that every relation counted is a characteristic-zero cyclotomic relation (field-
        independent counts; checked at two guarded primes).  Toy verdicts do NOT transfer to
        production; only the identities and the parameter-free inequalities are exercised.
Part C  scans the depth r at n = 2^30 to report where the depth-four cap enters the Wick budget.

Run:  nice -n 10 python3 scripts/probes/fb_depth_four_sector.py
"""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb, factorial, log2
from pathlib import Path
import sys
import time

import numpy as np

OUT = Path(__file__).resolve().parent / "_out_fb_depth_four_sector.txt"
_lines: list[str] = []


def emit(line: str = "") -> None:
    print(line, flush=True)
    _lines.append(line)


def odd_double_factorial(r: int) -> int:
    v = 1
    for i in range(1, r + 1):
        v *= 2 * i - 1
    return v


def wick(n: int, r: int) -> int:
    return odd_double_factorial(r) * n**r


def canonical_base(n: int, r: int, s: int) -> int:
    """G84/G98 canonical padding envelope base: C(r,s)^2 * (r-s)! * n^(r-s)."""
    return comb(r, s) ** 2 * factorial(r - s) * n ** (r - s)


def corrected_envelope(n: int, r: int, J: int, s: int) -> int:
    """G81 corrected (descending-factorial) envelope: J * P(r,s)^2 * (r-s)! * n^(r-s)."""
    perm = 1
    for i in range(s):
        perm *= r - i
    return J * perm**2 * factorial(r - s) * n ** (r - s)


def log2_ratio(a: int, b: int) -> float:
    """log2(a/b) for huge positive ints: shift each operand to <= 60 leading bits (exact
    integer shifts), take the float log of the shifted ratio, and add back the shifts."""
    sa, sb = max(0, a.bit_length() - 60), max(0, b.bit_length() - 60)
    return (sa - sb) + log2((a >> sa) / (b >> sb))


# --------------------------------------------------------------------------------------
# Part A: production arithmetic (exact)
# --------------------------------------------------------------------------------------


def part_a() -> None:
    emit("=" * 78)
    emit("PART A: production arithmetic at (n, r) = (2^30, 110), all assertions exact")
    emit("=" * 78)
    n, r = 2**30, 110
    W = wick(n, r)
    q = 2**30 * (2**128 + 192) + 1  # certified prize prime (Proth form), p == 1 mod 2^30
    emit(f"log2 Wick = 219!! * n^110 ~= {log2_ratio(W, 1):.3f}")
    emit(f"log2 q     = {log2_ratio(q, 1):.3f}")

    # G87W / G103F Stepanov parameters at production shape.
    B, t = 2**11, 2**30
    assert 2 <= B and 2 * B <= t and 2 * t <= B**3 and t * B <= q
    assert t * B == 2**41 <= q
    M_stepanov = 4 * B**2
    assert M_stepanov == 2**24 <= n // 5
    emit(f"Stepanov: B=2^11, t=2^30: 2B<=t, 2t<=B^3, tB=2^41<=q all hold; "
         f"M <= 4B^2 = 2^24 <= floor(n/5) = {n // 5} (margin 2^{log2((n // 5) / 2**24):.2f})")

    base4 = canonical_base(n, r, 4)
    caps = {
        "M = n/5 (G87P kernel)": (n // 5 + 1) * n**6 * base4,
        "M = 2^24 (G87W Stepanov, this file)": (2**24 + 1) * n**6 * base4,
        "M = 4 n^(2/3) (classical heuristic, NOT a theorem here)": (4 * round(n ** (2 / 3)) + 1) * n**6 * base4,
    }
    for name, cap in caps.items():
        emit(f"  depth-4 canonical cap [{name}]: log2(cap/Wick) = {log2_ratio(cap, W):+.3f}")
    assert caps["M = n/5 (G87P kernel)"] <= W, "G87P production_depth_four_kernel"
    assert caps["M = 2^24 (G87W Stepanov, this file)"] <= W
    # the known cutoff: the trivial n^7 fiber bound does NOT fit (G82/G89/G95 cutoff)
    cut = n**7 * base4
    assert cut > W
    emit(f"  trivial fiber n^7 canonical cap: log2(cap/Wick) = {log2_ratio(cut, W):+.3f}  (> 0: the cutoff)")

    # G97 shallow caps (corrected envelopes, core counts 1, n, n^3, n^5)
    shallow = (corrected_envelope(n, r, 1, 0) + corrected_envelope(n, r, n, 1)
               + corrected_envelope(n, r, n**3, 2) + corrected_envelope(n, r, n**5, 3))
    assert shallow <= W, "G97 production_shallow_caps_affordable"
    emit(f"  shallow caps depths 0-3 (G97): log2(sum/Wick) = {log2_ratio(shallow, W):+.3f}")

    cap4 = caps["M = 2^24 (G87W Stepanov, this file)"]
    total04 = shallow + cap4
    assert total04 <= W
    assert 10 * total04 <= W, "Lean: production_shallow_and_four_le_tenth_wick"
    emit(f"  depths 0-4 total: log2(total/Wick) = {log2_ratio(total04, W):+.3f};  "
         f"10 * total <= Wick holds  =>  residual for depths 5..110 >= 9/10 Wick")
    resid = W - total04
    emit(f"  exact residual fraction (Wick - total)/Wick = {resid / W:.6f}")

    # DC allowance at depth 4 is negligible: allPairs_4 <= n^8 * base4 (drop the equal-sum
    # constraint), versus q * cap4.
    allpairs4_upper = n**8 * base4
    emit(f"  DC allowance: log2(allPairs_4 upper / (q*cap4)) <= {log2_ratio(allpairs4_upper, q * cap4):+.1f}"
         "  (the relation weighting is load-bearing only at deep s)")
    emit("PART A OK")


# --------------------------------------------------------------------------------------
# Part B: toy exact census with cyclotomic norm guard
# --------------------------------------------------------------------------------------


def is_prime_trial(p: int) -> bool:
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    d = 3
    while d * d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def euler_phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if np.gcd(k, n) == 1)


def prime_factors(n: int) -> list[int]:
    fs, d, m = [], 2, n
    while d * d <= m:
        if m % d == 0:
            fs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fs.append(m)
    return fs


def guarded_primes(n: int, r: int, count: int) -> list[int]:
    """Primes p == 1 (mod n) with p > (2r)^phi(n): the cyclotomic norm guard for length-r
    equal-sum relations among n-th roots of unity (l1 norm <= 2r)."""
    guard = (2 * r) ** euler_phi(n)
    p = guard // n * n + 1
    out = []
    while len(out) < count:
        p += n
        if p > guard and is_prime_trial(p):
            out.append(p)
    return out


def order_n_generator(p: int, n: int) -> int:
    assert (p - 1) % n == 0
    fs = prime_factors(n)
    for a in range(2, p):
        g = pow(a, (p - 1) // n, p)
        if g != 1 and all(pow(g, n // f, p) != 1 for f in fs):
            return g
    raise RuntimeError("no generator")


def subgroup(p: int, n: int) -> list[int]:
    g = order_n_generator(p, n)
    H = [pow(g, k, p) for k in range(n)]
    assert len(set(H)) == n
    return H


def pair_count(H: list[int], p: int) -> dict[int, int]:
    pc: dict[int, int] = defaultdict(int)
    for a in H:
        for b in H:
            pc[(a + b) % p] += 1
    return pc


def quad_count_direct(H: list[int], p: int) -> dict[int, int]:
    qc: dict[int, int] = defaultdict(int)
    for a in H:
        for b in H:
            ab = (a + b) % p
            for c in H:
                abc = (ab + c) % p
                for d in H:
                    qc[(abc + d) % p] += 1
    return qc


def census(H: list[int], p: int, r: int) -> tuple[list[int], list[int], int]:
    """Exact depth partition of the r-fold energy of H in F_p.

    Returns (depthFiber[0..r], allPairs[0..r], E_r), computed at the multiset level with
    multinomial word weights.  depth(c, d) = r - sum_i min(c_i, d_i) is the G83M
    maximal-cancellation depth of any pair of words with count vectors c, d."""
    n = len(H)
    vecs, weights, sums = [], [], []
    for ms in combinations_with_replacement(range(n), r):
        cnt = Counter(ms)
        vec = [cnt.get(i, 0) for i in range(n)]
        w = factorial(r)
        for v in vec:
            w //= factorial(v)
        vecs.append(vec)
        weights.append(w)
        sums.append(sum(H[i] for i in ms) % p)
    V = np.array(vecs, dtype=np.int64)
    Wt = np.array(weights, dtype=np.int64)
    m = len(vecs)
    all_pairs = [0] * (r + 1)
    for i in range(m):
        depth = r - np.minimum(V, V[i]).sum(axis=1)
        contrib = np.bincount(depth, weights=Wt, minlength=r + 1)
        for s in range(r + 1):
            all_pairs[s] += int(weights[i]) * int(round(contrib[s]))
    by_sum: dict[int, list[int]] = defaultdict(list)
    for i, sg in enumerate(sums):
        by_sum[sg].append(i)
    fiber = [0] * (r + 1)
    energy = 0
    for idxs in by_sum.values():
        sub = V[idxs]
        wsub = Wt[idxs]
        tot = int(wsub.sum())
        energy += tot * tot
        for j, i in enumerate(idxs):
            depth = r - np.minimum(sub, V[i]).sum(axis=1)
            contrib = np.bincount(depth, weights=wsub, minlength=r + 1)
            for s in range(r + 1):
                fiber[s] += int(weights[i]) * int(round(contrib[s]))
    return fiber, all_pairs, energy


def part_b() -> None:
    emit()
    emit("=" * 78)
    emit("PART B: exact toy census of the identities (norm-guarded primes; no transfer claimed)")
    emit("=" * 78)
    cells = [(4, 4), (4, 6), (6, 4), (6, 6), (8, 4), (8, 5), (8, 6), (10, 4), (10, 5), (12, 4), (12, 5), (16, 4)]
    for n, r in cells:
        t0 = time.time()
        primes = guarded_primes(n, r, 2)
        guard = (2 * r) ** euler_phi(n)
        results = []
        for p in primes:
            H = subgroup(p, n)
            assert all(pow(h, n, p) == 1 for h in H)
            assert all((p - h) % p in H for h in H), "mu_n symmetric (n even)"
            pc = pair_count(H, p)
            assert sum(pc.values()) == n**2
            M = max(v for c, v in pc.items() if c != 0)
            # convolution identity and E_4 = sum_a quadCount(a)^2
            qc_direct = quad_count_direct(H, p)
            qc_conv = {a: sum(pc[c] * pc.get((a - c) % p, 0) for c in pc) for a in range(p)} if p <= 200000 else None
            if qc_conv is not None:
                for a in range(p):
                    assert qc_conv[a] == qc_direct.get(a, 0), (n, p, a)
            assert sum(qc_direct.values()) == n**4
            E4 = sum(v * v for v in qc_direct.values())
            assert all(v <= (M + 1) * n**2 for v in qc_direct.values()), "G87P quadCount_le"
            assert E4 <= (M + 1) * n**6, "G87P equalSumQuadPairs_le"
            fiber, allp, Er = census(H, p, r)
            assert sum(allp) == n ** (2 * r), "G96 sum_allPairsDepthFiber"
            assert sum(fiber) == Er, "G95/G96 depth partition of the energy"
            assert fiber[0] == allp[0], "G97 depthFiber_zero_eq"
            assert all(fiber[s] <= allp[s] for s in range(r + 1))
            if r >= 4:
                cap_actual = E4 * canonical_base(n, r, 4)
                cap_conc = (M + 1) * n**6 * canonical_base(n, r, 4)
                assert fiber[4] <= cap_actual, "G97 bridge + G98 canonical bound at depth 4"
                assert cap_actual <= cap_conc
                anomaly = p * fiber[4] - allp[4]
                results.append((p, M, E4, fiber[4], allp[4], anomaly, cap_actual, cap_conc, fiber[:]))
        # field independence at two guarded primes
        f1, f2 = results[0][8], results[1][8]
        assert f1 == f2, f"depth fibers differ between guarded primes at (n,r)=({n},{r})"
        assert results[0][2] == results[1][2]
        p, M, E4, f4, a4, anom, cA, cC, _ = results[0]
        Wt = wick(n, r)
        emit(f"(n={n:2d}, r={r}) guard (2r)^phi(n)={guard:>9d}  primes {primes}  [{time.time() - t0:5.1f}s]")
        emit(f"    M=max_{{c!=0}} pairCount={M:3d}  E_4={E4:>10d} <= (M+1)n^6={(M + 1) * n**6:>12d}  "
             f"(field-independent at both primes)")
        emit(f"    depthFiber_4={f4:>14d}  allPairs_4={a4:>16d}  anomaly q*fiber-allPairs={anom:>+18d}")
        emit(f"    caps: actual-core {cA:>16d}  concentration {cC:>18d};  toy Wick={Wt:>14d}  "
             f"(log2 cap_actual/Wick = {log2_ratio(cA, Wt):+.2f}: toy r~n regime, NOT production)")
    # G330-style sanity: the exceptional collision prime for order 8 is 17; the guard excludes it.
    n, r = 8, 4
    H17 = subgroup(17, 8)
    pc17 = pair_count(H17, 17)
    qc17 = quad_count_direct(H17, 17)
    E4_17 = sum(v * v for v in qc17.values())
    pg = guarded_primes(8, 4, 1)[0]
    Hg = subgroup(pg, 8)
    E4_g = sum(v * v for v in quad_count_direct(Hg, pg).values())
    emit(f"unguarded control: E_4(mu_8 in F_17) = {E4_17} versus guarded E_4(mu_8 in F_{pg}) = {E4_g}"
         f"  -> {'DIFFERENT (extra modular relations at p=17, cf. G330)' if E4_17 != E4_g else 'equal'}")
    emit("PART B OK")


# --------------------------------------------------------------------------------------
# Part C: r-scan at n = 2^30
# --------------------------------------------------------------------------------------


def part_c() -> None:
    emit()
    emit("=" * 78)
    emit("PART C: depth-four cap versus Wick as the moment order r varies (n = 2^30)")
    emit("=" * 78)
    n = 2**30
    for label, M in (("M = 2^24 (Stepanov)", 2**24), ("M = n/5", n // 5)):
        first = None
        for r in range(8, 400):
            cap = (M + 1) * n**6 * canonical_base(n, r, 4)
            if cap <= wick(n, r):
                first = r
                break
        emit(f"  [{label}] smallest r with depth-4 cap <= Wick: r = {first}")
        for r in (60, 80, 100, 110, 120, 158, 200):
            cap = (M + 1) * n**6 * canonical_base(n, r, 4)
            emit(f"      r={r:3d}: log2(cap/Wick) = {log2_ratio(cap, wick(n, r)):+8.2f}")
    emit("PART C OK")


def main() -> int:
    part_a()
    part_b()
    part_c()
    emit()
    emit("VERDICT: the depth-four raw-cardinality sector fits < 2^-3.9 of one production Wick budget")
    emit("         (M = 2^24 from G87W/G103F); depths 0-4 together use < 1/10 of the budget; the")
    emit("         signed/centered depth-four obligation is therefore discharged with >= 9/10 Wick")
    emit("         residual for depths 5..110.  Toy census: identities exact and field-independent")
    emit("         at guarded primes.  Production DCEnergyBound / CORE remain OPEN (depths >= 5).")
    OUT.write_text("\n".join(_lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
