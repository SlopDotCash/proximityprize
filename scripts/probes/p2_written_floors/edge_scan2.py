import sys
if len(sys.argv) > 1:
    sys.exit('usage: edge_scan2.py')
from mirror import N, sub
from optimize_mirror import min_s
rate = 2
d = N // rate - 1
for e in [310_285_000, 310_286_000, 310_287_000, 310_288_000, 310_289_000, 310_290_000]:
    t = N - e; H = e // 256 + 1; c = t - e // H
    out = []
    for p, u in [(0, 0), (1, 1), (4, 1), (5, 1), (6, 1)]:
        v1 = (sub(26 * t, p * u * d) - 1) // d
        out.append((p, v1, min_s(26, v1, u, p, N, d, t, c, hi=1 << 26)))
    print(e, out, flush=True)
