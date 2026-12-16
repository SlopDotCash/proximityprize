"""Order-four profiles on supports truncated by total jet degree, with and without a cap b4 <= c.

The support: exponents with b1+2b2+3b3+4b4 <= W, x + D(a+b1+..+b4) < mA (D = k-1), total jet
degree a+b1+..+b4 <= v, and optionally b4 <= c.  It is closed under the value translations
(CappedPartitionSupport, at d = 4), so one origin rank bounds every site.  As in
order4_obstruction.py the rank is the order-four block-min bound (rows of block (t,z):
C4(t, W+m-(z+t)) - C4(t, W-(z+t)); columns: Cc(t, W+1) - Cc(t, W-z), with Cc the capped count),
and the surplus is 2^30 r < sum_{t<=v} Cc(t,W+1)(mA - Dt).  Only v <= j0(2^128) - 1 = 3/6/9/16
is scanned: from FourthOrderListObstruction.charge_gt, larger jet degrees do not fit any budget
below 2^128.  W runs over [4, 4v], m over [1, 5 v/0.2 + 2] (a larger m forces fewer than 0.2 n
errors, see order4_obstruction.py), c over [1, W/4] (c = 0 removes Y4).

Part 1 (no budget, as in order4_obstruction.py Part 2): least A over truncated uncapped supports
and over truncated capped supports.
Part 2 (budget): the same with tieredSum (2^30) A k k v e 4 <= B, e = min(c, W/4), for B_BLS and
2^118, at every rate.

Usage: order4_truncated.py [RATES]   (default 2,4,8,16)
"""
import sys
def _validate_rates(argv):
    if len(argv) > 1:
        sys.exit("usage: order4_truncated.py [RATES]")
    if not argv:
        return None
    if not all(x.isascii() and x.isdigit() for x in argv[0].split(",")):
        sys.exit("usage: order4_truncated.py [RATES]")
    try:
        rates = [int(x) for x in argv[0].split(",")]
    except ValueError:
        sys.exit("RATES must be comma-separated integers")
    if any(den not in (2, 4, 8, 16) for den in rates):
        sys.exit("rates must be among [2, 4, 8, 16]: the order-three "
                 "comparison is only tabulated for those")
    if len(set(rates)) != len(rates):
        sys.exit("rates must not repeat an earlier rate")
    return rates
_rates = _validate_rates(sys.argv[1:]) if __name__ == "__main__" else None
import time
from fractions import Fraction as Fr
import numpy as np
from fo4core import n, B_BLS, tsub, Prefix, tiered

RATES = [2, 4, 8, 16]
ORDER3 = {2: 344324636, 4: 590526857, 8: 753349117, 16: 859955369}  # ThirdOrderCappedLists BLS


def j0_all(k, B):
    j = 1
    while j * (1 + 2 * k * (j - 1)) ** 4 <= B:
        j += 1
    return j


def budget_table(k, B, vmax):
    """Ab[e][v]: least A in [k, n] with tieredSum (2^30) A k k v e 4 <= B (n+1 if none)."""
    tab = {}
    for e in range(0, 4 * vmax // 4 + 1):
        for v in range(vmax + 1):
            if tiered(n, k, k, v, e, 4) > B:
                tab[e, v] = n + 1
                continue
            lo, hi = k, n
            if tiered(lo, k, k, v, e, 4) <= B:
                tab[e, v] = lo
                continue
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (lo, mid) if tiered(mid, k, k, v, e, 4) <= B else (mid, hi)
            tab[e, v] = hi
    return tab


def run(den, budgets):
    k = n // den
    D = k - 1
    vmax = j0_all(k, 2 ** 128) - 1
    P = Prefix(4, vmax)
    S = P.S
    pre = P.pre
    ts = np.arange(vmax + 1, dtype=np.int64)[:, None]
    tabs = {lab: budget_table(k, B, vmax) for lab, B in budgets}
    best = {}
    mcap = int(5 * vmax / 0.2) + 2
    for W in range(4, 4 * vmax + 1):
        for capped in (False, True):
            caps = range(1, W // 4 + 1) if capped else [W // 4]
            for c in caps:
                q = np.zeros_like(pre)
                sh = 4 * (c + 1)
                if c + 1 <= vmax and sh <= S:
                    q[c + 1:, sh:] = pre[:vmax + 1 - (c + 1), :S + 1 - sh]
                capt = pre - q
                cw1 = capt[:, min(W + 1, S)]
                S0 = np.cumsum(cw1)
                S1 = np.cumsum(cw1 * ts[:, 0])
                e = min(c, W // 4)
                for m in range(1, mcap + 1):
                    z = np.arange(W + m, dtype=np.int64)[None, :]
                    rows = (pre[ts, np.clip(W + m - (z + ts), 0, S)]
                            - pre[ts, np.clip(W - (z + ts), 0, S)])
                    cols = cw1[:, None] - capt[ts, np.clip(W - z, 0, S)]
                    R = np.cumsum(np.minimum(rows, cols).sum(axis=1))
                    for v in range(1, vmax + 1):
                        if 4 * v < W or m > int(5 * v / 0.2) + 2:
                            continue
                        A = int((n * int(R[v]) + D * int(S1[v])) // (m * int(S0[v]))) + 1
                        A = max(A, D * v // m + 1)
                        if A > n:
                            continue
                        kind = "capped" if capped else "uncapped"
                        rec = (A, v, W, m, c, int(R[v]))
                        key = ("none", kind)
                        if key not in best or A < best[key][0]:
                            best[key] = rec
                        for lab, _ in budgets:
                            Ab = max(A, tabs[lab][e, v])
                            if Ab > n:
                                continue
                            key = (lab, kind)
                            if key not in best or Ab < best[key][0]:
                                best[key] = (Ab, v, W, m, c, int(R[v]))
    return vmax, best


def main():
    rates = _rates if _rates is not None else RATES
    print("command: python3 order4_truncated.py " + " ".join(sys.argv[1:]))
    budgets = [("B_BLS", B_BLS), ("2^118", 2 ** 118)]
    t0 = time.time()
    for den in rates:
        vmax, best = run(den, budgets)
        for lab in ("none", "B_BLS", "2^118"):
            for kind in ("uncapped", "capped"):
                if (lab, kind) not in best:
                    print(f"rate 1/{den} jet degree <= {vmax}, budget {lab}, truncated {kind}: none")
                    continue
                A, v, W, m, c, r = best[lab, kind]
                cap = f" c={c}" if kind == "capped" else ""
                print(f"rate 1/{den} jet degree <= {vmax}, budget {lab:5s}, truncated {kind:8s}: "
                      f"least A={A} -> {n - A} errors ({(n - A) / n:.5f} n) [v={v} W={W} m={m}{cap} "
                      f"r={r}]; capped order three (BLS): {ORDER3[den]}")
        sys.stdout.flush()
    print(f"[{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
