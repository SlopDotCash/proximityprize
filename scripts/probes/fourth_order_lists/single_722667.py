"""Half-rate safety from the single factor at 722 million. See single-722667.md."""

import argparse
from math import ceil
from unittest.mock import patch

if __package__:
    from . import eight_middle
    from . import primary_7228 as pr
    from . import residual_synthesis as rs
else:
    import eight_middle
    import primary_7228 as pr
    import residual_synthesis as rs

sh = eight_middle.sh
D, N, K = pr.D, pr.N, pr.K
A, REF = 722667000, 722700000
G = A - D + 4
ROW = pr.L_ROW
TESTS = ((29, 8), (26, 9), (22, 10))
OLD = {23: 205535, 24: 269020, 25: 310913}
CENTERS = {
    (8, 21): 16,
    (8, 22): 17,
    (8, 26): 20,
    (8, 27): 20,
    (8, 28): 21,
    (9, 24): 18,
    (9, 25): 19,
}
SECTION = 3400000, 2057150


def coverage():
    assert (N, K, D, G) == (2**30, 2**29, 536870911, 185796093)
    assert REF == 722700000 and N - A + 1 == 351074825
    assert rs.ap.N == N and rs.ap.D == D and rs.ap.A == 722000000 < A < REF
    assert rs.REMAINING == 146759943553630590310599705471681762236
    assert len(rs.TERMINAL) == 268 and 3 * G > D
    assert ROW == (480000, 353662, 645846, 66060, 2264404)
    kept = set()
    for q, w, d in rs.TERMINAL:
        assert q >= 1 and w <= 15 and d <= 49
        if all(d < i or w < j for i, j in TESTS):
            kept.add((q, w, d))
    old = {(1, 8, d) for d in OLD}
    new = {(1, w, d) for w, d in CENTERS}
    assert old.isdisjoint(new) and old | new == kept and len(kept) == 10
    assert eight_middle.A == 722800000 and eight_middle.CAPS == (3400000, 1947150)
    assert all(x <= y for x, y in zip(eight_middle.CAPS, SECTION))
    assert max(SECTION) < K - 2600 and max(ROW[1:3]) < K - 2600
    assert 6 * A >= N and 10 * (A - K) >= N and 0 < A - D < N // 4
    assert N * N - 14 >= N * (A - D) and 150 * A + 300 * K * N < N * N * A
    for d, floor in OLD.items():
        transferred = floor - (eight_middle.A - A)
        assert transferred > 0
        print("old degree, floor", d, transferred)
    # b = m + j*alpha and b > (alpha+1)*(d+w) imply b < 3m when 3j <= 2(d+w).
    with eight_middle.wc.parameters(A):
        for w, d in CENTERS:
            for mu in range(3 * d, 3 * d + 2 * w + 1):
                (m, W, c, C), j, scale = profile(d, w, 1, mu)
                assert 3 * j <= 2 * (d + w) and W // scale <= SECTION[1]
                assert scale == 2 and SECTION[0] == 6800000 // scale
                eight_middle.wc.support(
                    (3 * (m // scale), W // scale, SECTION[0], c // scale, C // scale)
                )
    charges = []
    for d, w, u, z in [(49, 15, ROW[2], ROW[1]), (28, 8, *SECTION), (25, 9, *SECTION)]:
        cap = ceil(pr.ep.phi(d, w, u, z) * pr.GRAPH)
        assert cap < rs.REMAINING
        charges.append(cap)
        print("degree, weight, ceiling", d, w, cap)
    print("single triples, survivors", len(rs.TERMINAL), sorted(kept))
    assert rs.REMAINING - max(charges) == 142203143617882770510709780127745366744
    print("least population reserve", rs.REMAINING - max(charges))
    print("agreements, radius, first failure floor", A, N - A, N - A + 1)


def cofactor():
    z, _, _, _, cost = pr.source(ROW)
    surplus = ROW[0] * A * z - cost
    assert surplus == 13819068670828485003157955459513569218
    print("L surplus", surplus, flush=True)
    pr.threshold.cache_clear()
    try:
        with patch.multiple(pr, A=A, G=G, SURPLUS={ROW: surplus}):
            for (d, w), target in zip(TESTS, (186165161, 186356637, 185802980), strict=True):
                ratio = pr.threshold(d, w, 1, (3 * d + 1, 3), row=ROW)
                print("first degree, weight, ceiling", d, w, ceil(ratio), flush=True)
                assert ceil(ratio) == target > G
    finally:
        pr.threshold.cache_clear()


def profile(d, w, q, mu):
    assert q == 1
    if d == 21:
        spec = (5035500, 4114300, 771300, 24120100 if mu <= 73 else 23820100)
    elif mu <= 3 * d + 9:
        spec = (5035500, 3994300, 771300, 24120100)
    else:
        spec = (5045500, 3994300, 771300, 23820100)
    return spec, CENTERS[w, d], 2


def signed():
    """Keep the reference prices fixed and transfer by the exact slope."""
    counter = sh.prices.cached_counter()
    grades = contacts = 0
    with (
        patch.object(sh.h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        patch.multiple(sh, A=REF, G=REF - D + 4),
        patch.object(sh, "profile", profile),
    ):
        for w, d in CENTERS:
            rows = []
            for mu in range(3 * d, 3 * d + 2 * w + 1):
                (m, W, c, C), j, scale = profile(d, w, 1, mu)
                value, grade, g, alpha, b = sh.compare(d, w, 1, mu)
                assert grade == mu and b == m // scale + j * alpha
                rows.append((value - (REF - A), mu, g, alpha, b))
                grades += 1
                contacts += d + w + 1
            assert min(rows)[0] > 0
            print("weight, degree, minimum", w, d, min(rows), flush=True)
    assert (grades, contacts) == (123, 4184)


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    coverage()
    cofactor()
    if full:
        signed()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--full", action="count", help="also replay all seven new signed tests")
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
