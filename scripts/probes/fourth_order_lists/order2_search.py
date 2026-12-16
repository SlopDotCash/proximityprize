"""Order-2 list profiles at n = 2^30 (D = k-1, L = mA, jet cap v) for the budget 2^118
(every prime p >= 2^246), with the actual-stage common-order bound
directJetCommonOrderSum (2^30) A k k v 2 (or the tiered bound at d = 2).
Prints, for each m, the best W and the least A, the list bound, and the kernel block count
sum_{t<=v} (W+m-t)_+.
Usage: order2_search.py RATE BUDGET MODE M1,M2,... [WFRAC_LO WFRAC_HI]
"""
import sys
if __name__ == "__main__" and len(sys.argv) not in (5, 6, 7):
    sys.exit("usage: order2_search.py RATE BUDGET MODE M1,M2,... [WFRAC_LO WFRAC_HI]")
if __name__ == "__main__" and not all(x.isascii() and x.isdigit() for x in [sys.argv[1]] + sys.argv[4].split(",")):
    sys.exit("usage: order2_search.py RATE BUDGET MODE M1,M2,... [WFRAC_LO WFRAC_HI]")
import time
from fractions import Fraction as Fr
from fo4core import n, BUDGETS, tsub, Prefix, block_rows, dsip, common, tiered

def least_A2(k, m, W, B, P, vmax, mode):
    D = k - 1
    blk, cnt = block_rows(P, m, W, vmax)
    R = C0 = C1 = 0
    best = None
    for v in range(vmax + 1):
        R += blk[v]; C0 += cnt[v]; C1 += v * cnt[v]
        lowA, highA = -(-(D * v + 1) // m), (D * (v + 1)) // m
        if lowA > highA or C0 == 0:
            continue
        A = max(lowA, (n * R + D * C1) // (m * C0) + 1)
        if A > highA:
            continue
        if best is None or A < best[0]:
            best = (A, v)
    return best

if __name__ == "__main__":
    try:
        den = int(sys.argv[1]); bkey = sys.argv[2]; mode = sys.argv[3]
        ms = [int(x) for x in sys.argv[4].split(',')]
        wlo = float(sys.argv[5]) if len(sys.argv) > 5 else 0.30
        whi = float(sys.argv[6]) if len(sys.argv) > 6 else 0.60
        if (den not in (2, 4, 8, 16) or bkey not in BUDGETS
                or mode not in ("common", "tiered") or any(m < 1 for m in ms)
                or not (0 <= wlo <= whi < float("inf"))
                or any(int(whi * m) < max(1, int(wlo * m)) for m in ms)):
            raise ValueError
    except (ValueError, OverflowError):
        sys.exit("usage: order2_search.py RATE BUDGET MODE M1,M2,... [WFRAC_LO WFRAC_HI]")
    print("command: python3 " + " ".join([__import__("os").path.basename(sys.argv[0])] + sys.argv[1:]))
    k = n // den; B = BUDGETS[bkey]
    afrac = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[den]
    for m in ms:
        t0 = time.time()
        vmax = int(m * afrac * den) + 6
        P = Prefix(2, vmax)
        res = {}
        def ev(W):
            if W not in res:
                res[W] = least_A2(k, m, W, B, P, vmax, mode)
            return res[W]
        # golden-ish scan over W
        Ws = list(range(max(1, int(wlo * m)), int(whi * m) + 1, max(1, m // 40)))
        for W in Ws: ev(W)
        Wb = min((w for w in res if res[w]), key=lambda w: res[w][0])
        step = max(1, m // 40)
        while step >= 1:
            imp = True
            while imp:
                imp = False
                for W in (Wb - step, Wb + step):
                    if W >= 1 and ev(W) and res[W][0] < res[Wb][0]:
                        Wb = W; imp = True
            step //= 2
        A, v = res[Wb]
        bound = common(A, k, k, v, 2) if mode == "common" else tiered(A, k, k, v, Wb // 2, 2)
        blocks = sum(tsub(Wb + m, t) for t in range(v + 1))
        print(f"rate 1/{den} m={m}: W={Wb} v={v} A={A} errors={n-A} ({(n-A)/n:.6f} n) "
              f"bound=2^{float(bound).hex() and (int(bound).bit_length()-1)} fits={bound <= B} "
              f"blocks={blocks} [{time.time()-t0:.0f}s]")
        sys.stdout.flush()
