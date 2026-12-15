#!/usr/bin/env python3
"""Independent exact verifier for EighthLargeMinorCoverObstructions.lean."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
N = 2**30
K = 2**27
D = K - 1
BUDGET = 2 * N
RES4 = 110297
STEPANOV = 3143679

LARGE_PAIRS = [
    (1, 22369621, 12), (1, 44739242, 6), (1, 67108863, 4), (1, 134217726, 2),
    (2, 5368709, 50),  (2, 26843545, 10), (2, 134217725, 2),
    (3, 4329604, 62),  (3, 33554431, 8),  (3, 67108862, 4), (3, 134217724, 2),
    (4, 3273603, 82),  (4, 44739241, 6),  (4, 134217723, 2),
]


def check_local_inequality() -> int:
    checked = 0
    for in_h in (False, True):
        for in_y in (False, True):
            for w in ([0] if not in_h else range(5)):
                for ell in range(6):
                    for mu in range(6):
                        for e in ([0] if not in_y else range(1, 5)):
                            if ell == 0 and w > 3:
                                continue
                            if ell == 0 and (not in_y) and w > 2:
                                continue
                            if ell == 0 and (not in_y) and w == 2 and mu < 1:
                                continue
                            if ell == 0 and in_y and w == 3 and mu < 1:
                                continue
                            total = 8 * ell + 4 * mu + (2 * e if in_y else 0)
                            exc = max(0, w - 1) if in_h else 0
                            delta = (e - 1 if in_h else e) if in_y else 0
                            extra_det = max(0, mu - 1) if in_h else mu
                            rep_loc = max(0, ell - 1)
                            loc_on_y = 1 if (ell >= 1 and in_y) else 0
                            lhs = 2 * ell + 2 * mu + 2 * delta + 2 * extra_det + 6 * rep_loc + 2 * loc_on_y + 2 * exc
                            assert lhs <= total, f"Failed at {(in_h, in_y, w, ell, mu, e)}: {lhs} > {total}"
                            checked += 1
    return checked


def main() -> None:
    checked = check_local_inequality()
    counts = [sum(1 for a, _, _ in LARGE_PAIRS if a + 1 <= s) for s in range(5)]
    assert counts == [0, 0, 4, 7, 11]
    h012 = 3 * (5 * K + 1)
    s1_max = D + 10 + 6
    m3_s3 = s1_max // 2
    m3_s4 = s1_max // 3
    m3_nd = STEPANOV + s1_max // 2
    assert h012 + m3_s3 + RES4 == 2080485091 < BUDGET
    assert h012 + m3_s4 + RES4 == 2058115467 < BUDGET
    assert h012 + m3_nd + RES4 == 2083628770 < BUDGET
    print(f"ALL LARGE MINOR-COVER OBSTRUCTION CHECKS PASSED ({checked} local cases; surviving by s={counts}; m=2 caps 2,080.5M / 2,058.1M / 2,083.6M < 2^31)")


if __name__ == "__main__":
    main()
