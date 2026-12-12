"""Where order three overtakes order two below P_BLS.

For the budgets 2^118, 2^120, 2^122, 2^124 (every prime p >= 2^246, 2^248, 2^250, 2^252) this
prints, at rate 1/2:
  * the natural tiered order-three family of ThirdOrderTieredLists (jet cap v with
    D v < mA <= D(v+1), e = W/3; order3_tiered_search.search, mode "tiered"); this reproduces
    crossover_r2.out of the first worker;
  * the capped and truncated family of ThirdOrderCappedLists (order3_capped_trunc_search.search);
and, at every rate, the capped family at 2^118 and 2^120.  The reference is the kernel-checked
order-two floor of SecondOrderSponsorLists (budget 2^96, so valid for every p >= 2^224):
340,677,306 / 583,726,647 / 745,667,914 / 852,782,123 errors.

Usage: crossover_r2.py [JOBS]
"""
import sys
import time

# Validate JOBS before importing the search machinery: a non-numeric
# value tracebacked, extra arguments were dropped, and a non-positive
# job count was handed to the capped search unchecked.
if len(sys.argv) > 2:
    sys.exit("usage: crossover_r2.py [JOBS]")
try:
    _jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
except ValueError:
    sys.exit(f"JOBS must be an integer, got {sys.argv[1]!r}")
if _jobs <= 0:
    sys.exit("JOBS must be positive")
import fo4core
from order3_tiered_search import search as tiered_search
from order3_capped_trunc_search import search as capped_search

n = 2 ** 30
ORDER2 = {2: 340677306, 4: 583726647, 8: 745667914, 16: 852782123}
# capped-family windows per rate: m, W, c ranges and the largest truncation v
WIN = {2: (10, 110, 4, 70, 0, 23, 160), 4: (10, 110, 4, 85, 0, 28, 220),
       8: (10, 110, 4, 100, 0, 33, 290), 16: (10, 110, 4, 110, 0, 36, 380)}


def main():
    jobs = _jobs
    print("command: python3 crossover_r2.py " + " ".join(sys.argv[1:]))
    print("natural tiered window: m in [10,110], W in [5,70]; capped windows (m, W, c, vmax): "
          + "; ".join(f"1/{d}: m {w[0]}-{w[1]}, W {w[2]}-{w[3]}, c {w[4]}-{w[5]}, v <= {w[6]}"
                      for d, w in WIN.items()))
    sys.stdout.flush()
    t0 = time.time()
    for e in (246, 248, 250, 252):
        fo4core.BUDGETS[str(e)] = 2 ** (e - 128)
        nat = tiered_search(2, str(e), "tiered", 10, 110, 5, 70, verbose=False)
        A, m, W, v = nat[0]
        cap = capped_search(2, str(e), *WIN[2], jobs)
        a, cm, cW, cv, cc, kind = cap[0]
        print(f"B=2^{e - 128} (p >= 2^{e}) rate 1/2: natural tiered order 3 best errors={n - A} "
              f"m={m} W={W} v={v}; capped/truncated order 3 best errors={n - a} m={cm} W={cW} "
              f"v={cv} c={cc} [{kind}]; order two (m=300, kernel-checked): {ORDER2[2]}")
        sys.stdout.flush()
    for e in (246, 248):
        for den in (4, 8, 16):
            cap = capped_search(den, str(e), *WIN[den], jobs)
            a, cm, cW, cv, cc, kind = cap[0]
            verdict = "beats" if n - a > ORDER2[den] else "below"
            print(f"B=2^{e - 128} (p >= 2^{e}) rate 1/{den}: capped/truncated order 3 best "
                  f"errors={n - a} m={cm} W={cW} v={cv} c={cc} [{kind}], {verdict} order two "
                  f"{ORDER2[den]} ({n - a - ORDER2[den]:+d})")
            sys.stdout.flush()
    print(f"[{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
