"""Independent exact re-check of the order-2 stratified MCA certificates (so_mca_opt.py output),
mirroring StratifiedSecondOrderProduction.exact_recovery: jet_cap, origin_rank = blockBudget,
source_card_lower = sourceBudget, surplus n*r < N, height H = n r v/(N - n r),
stage units r = 0,1,2 <= C (integer), total H + C*sum_{t<=v} t^3 <= B."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from hdcore import blockBudget2, sourceBudget2, stageUnit
n = 2**30
cases = [  # den, m, W, v, A, L, logB
    (2, 24, 9, 33, 744914810, 542871621, 127),
    (4, 26, 15, 48, 502916999, 277623645, 127),
    (8, 26, 19, 65, 339471580, 143551600, 127),
    (16, 26, 23, 89, 230412964, 75754719, 127),
    # in-tree profiles for comparison (BLS budget)
    (4, 25, 15, 46, 503316480, 277595815, None),
    (8, 26, 19, 65, 339738624, 143877210, None),
    (16, 24, 21, 82, 230686720, 75451334, None),
]
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
for (den, m, W, v, A, L, logB) in cases:
    k = n // den; D = k - 1
    assert m*A <= D*(v+1) and (m*A - 1)//D == v
    r = blockBudget2(m, W, v); N = sourceBudget2(D, m*A, W, v)
    assert n*r < N
    H = n*r*v // (N - n*r)
    units = [stageUnit(s, n, k, L, A, H) for s in range(3)]
    C = max(-(-u.numerator // u.denominator) for u in units)
    total = H + C*sum(t**3 for t in range(v+1))
    cap = 2**logB if logB else P_BLS // 2**128
    assert k <= L <= A and 2 < k
    print(f"rate 1/{den} m={m} W={W} v={v} A={A} e={n-A}: r={r} N={N} H={H} C bits {C.bit_length()} total bits {total.bit_length()} <= cap({cap.bit_length()} bits): {total <= cap}")
