"""Verify the 722394512 agreement proof in focused-grades.md."""

import argparse
from functools import cache
from math import ceil

if __package__:
    from . import combined_7224 as previous
else:
    import combined_7224 as previous

ref = previous.pr
pr = ref.pr
N, D, A = ref.N, ref.D, 722394512
G = A - D + 4
# weight, degree -> (increment first excluded, caps, height numerator, denominator)
GRADE = {
    (11, 24): (22, (20000000, 14822000, 26910000, 2778000, 93720000), 1, 3),
    (11, 25): (18, (20000000, 14816000, 26910000, 2776000, 93812000), 1, 3),
    (11, 26): (12, (65000000, 48092883, 87461251, 9004080, 305604761), 19, 55),
    (12, 22): (8, (65000000, 47901945, 87461257, 8973978, 306226395), 19, 55),
}
SCHEDULES = {
    21: (
        (47765638, 0),
        (35757137, 3616),
        (22733435, 7472),
        (8605286, 11655),
        (0, 16192),
    ),
    22: (
        (45048524, 0),
        (39443466, 1688),
        (33244034, 3488),
        (26386774, 5479),
        (18802803, 7681),
        (10416350, 10116),
        (1137867, 12810),
        (0, 15789),
    ),
}
EIGHT_CAP = 182568899566693091476070331610453347


@cache
def surplus(spec, hits):
    m, W, v, c, h = spec
    assert 4 * c <= W <= v < pr.K - 2600 and h >= 3 * v and m * N + 5 < pr.B
    z, p, u, rank, cost = pr.prior.source(spec)
    assert cost == D * p - u + N * rank
    return m * hits * z - cost


def margin(w, d, extra, spec, a, b, *, hits=A):
    """A separate regular cofactor section witnesses each necessary inequality."""
    m, W, v, c, h = spec
    gamma = hits - D + 4
    assert 0 < a * D <= b * gamma
    cases = {
        (ww, dd)
        for _, ww, dd in ref.rs.TERMINAL
        if ((ww, dd) == (w, d) if extra else ww >= w and dd >= d)
    }
    charge = max(
        ceil(pr.ep.GRAPH * pr.ep.phi(max(dd, ww + 1), ww, v, W)) for ww, dd in cases
    )
    assert charge < ref.REMAINING
    y, i, j, k, r, l = (pr.hl.LinearForm(t + (0,)) for t in pr.hl.I)
    x = i + j + k + r
    t = y + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c))]
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * k + 4 * r + w * l - W,
        r + l - c,
        3 * t + 2 * x + (3 * d + extra) * l - h,
        b * t + (b * d + a) * l - (b * (m * hits + W + gamma) // D),
    ]
    mass = pr.hl.count(box, cuts)
    assert mass == pr.hl.count(box, cuts, k=100003) > 0
    floor = (surplus(spec, hits) + mass - 1) // mass - gamma
    print(
        "weight, degree, shift, margin, charge", w, d, extra, floor, charge, flush=True
    )
    assert floor > 0
    return floor


def primary():
    assert (N, D, G) == (2**30, 2**29 - 1, 185523605)
    assert ref.rs.ap.A == 722000000 and len(ref.rs.TERMINAL) == 268
    assert all(q >= 1 and w >= 8 and (w < 13 or d >= 22) for q, w, d in ref.rs.TERMINAL)
    assert ref.TOP == {8: 35, 9: 33, 10: 30, 11: 26, 12: 22, 13: 21}
    assert ref.TERMINAL == frozenset(
        (q, w, d) for q, w, d in ref.rs.TERMINAL if d <= ref.TOP[min(w, 13)]
    )
    assert (
        min(margin(w, d + 1, 0, pr.L_ROW, 1, 3) for w, d in ref.TOP.items()) == 145372
    )
    assert min(margin(w, d, *test) for (w, d), test in GRADE.items()) == 64
    assert {key: test[0] - 1 for key, test in GRADE.items() if key[0] == 11} == {
        key: cap for key, cap in ref.CAPS.items() if key[0] == 11
    }
    assert GRADE[12, 22][0] == 8
    assert all(3 * r + q < 12 or 2 * r >= 8 for q in (1, 2) for r in range(13))


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cover = previous.verify()
    if full:
        ref.rs.verify()
        primary()
        # Every affine floor drops by exactly the change in the marking.
        assert previous.affine.verify() < ref.REMAINING
        assert previous.eight.verify_at(A, 403785851, SCHEDULES, EIGHT_CAP) == EIGHT_CAP
        assert previous.signed.verify(A) < ref.REMAINING
        assert previous.higher.verify(A) < ref.REMAINING
    assert ref.A - A == 5488 and previous.affine.MINIMUM - (ref.A - A) == 4212
    for q, w, d in cover:
        if w == 8:
            cover[q, w, d] = previous.eight.cost(d, SCHEDULES)
    assert max(v for (_, w, _), v in cover.items() if w == 8) == EIGHT_CAP
    assert set(cover) == ref.TERMINAL and len(cover) == 55
    assert max(cover.values()) == 7757159263955670273527207422825267248 < ref.REMAINING
    assert N - A + 1 == 351347313
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="replay all primary and terminal calculations",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
