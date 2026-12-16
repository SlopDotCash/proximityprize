"""Half-rate list safety at 722382500 hits. See extended-722382.md."""

import argparse
from unittest.mock import patch

if __package__:
    from . import retained_722389 as base
else:
    import retained_722389 as base

prev, ref, prior = base.prev, base.ref, base.prior
N, D, A = ref.N, ref.D, 722382500
TOP = {8: 36, 9: 33, 10: 30, 11: 27, 12: 22, 13: 21}
DEGREES = {8: 2916775, 9: 1186377, 10: 773663, 11: 1979679, 12: 250788, 13: 9290414}
# Weight, degree -> first excluded increment, profile, margin
GRADE = {
    (11, 25): (19, base.GRADE[11, 25][1], 70176),
    (11, 26): (15, base.GRADE[11, 26][1], 207967),
    (11, 27): (7, base.DEGREE[11][0], 144292),
    (12, 22): (14, base.GRADE[12, 22][1], 249101),
}
SCHEDULES = {
    21: (
        (48620474, 0),
        (37348268, 3398),
        (25121661, 7018),
        (11861533, 10944),
        (0, 15203),
    ),
    22: (
        (45920653, 0),
        (41028527, 1481),
        (35617801, 3052),
        (29631906, 4790),
        (23012290, 6712),
        (15690073, 8838),
        (7589482, 11190),
        (0, 13791),
    ),
}
EXTRA = {(1, 8, 36), (1, 11, 27), (2, 11, 27)}


def primary():
    assert (N, D, A - D + 4) == (2**30, 2**29 - 1, 185511593)
    assert ref.rs.ap.A == 722000000 and len(ref.rs.TERMINAL) == 268
    assert all(q >= 1 and w >= 8 for q, w, _ in ref.rs.TERMINAL)
    assert TOP.keys() == DEGREES.keys() == base.DEGREE.keys()
    assert {key: e - 1 for key, (e, _, _) in GRADE.items()} == {
        (11, 25): 18,
        (11, 26): 14,
        (11, 27): 6,
        (12, 22): 13,
    }
    for w, cap in TOP.items():
        assert (
            prior.margin(w, cap + 1, 0, base.DEGREE[w][0], 1, 3, hits=A) == DEGREES[w]
        )
    for (w, d), (e, sp, expected) in GRADE.items():
        assert prior.margin(w, d, e, sp, 1, 3, hits=A) == expected


def eight():
    e = prev.eight
    assert e.verify_at(A, 417278572, SCHEDULES, prior.EIGHT_CAP) == prior.EIGHT_CAP
    # Check the degree 36 extension on the full range of contacts.
    counter = e.er.prior.prior.sh.prices.cached_counter()
    with (
        patch.dict(e.AFFINE, {36: (*e.u.COMMON, 27, 1991)}),
        patch.object(e.u.wc.h.tc, "count", counter),
        patch.object(e.er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        assert e.affine(36, A=A) == 1321670


def affine():
    a = prev.affine
    e = a.eight
    assert 6 * A >= N and 10 * (A - ref.K) >= N
    assert e.COMMON == (140000, 120492, 188109, 24727)
    assert set(a.TABLE) == {(1, 9, d) for d in range(25, 34)} | {
        (q, 10, d) for q in (1, 2) for d in range(26, 31)
    }
    counter = e.er.prior.prior.sh.prices.cached_counter()
    floors = {}
    with (
        patch.object(e.wc.h.tc, "count", counter),
        patch.object(e.er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        for key in list(a.TABLE):
            q, w, d = key
            m, j, rho = (
                (141150, 20, 1992 - 4 * q)
                if (w, d) == (10, 26)
                else (e.COMMON[0], *a.TABLE[key])
            )
            sp = (m, *e.COMMON[1:])
            assert max(sp) < ref.K - 2600 and (m + rho * j) * N + 5 < ref.B
            with patch.object(e, "COMMON", sp), patch.dict(a.TABLE, {key: (j, rho)}):
                floors[key] = a.affine(*key, hits=A)
    assert floors[1, 10, 26] == 16821
    assert min(floors.values()) == floors[2, 10, 26] == 16640
    assert (
        max(a.cost(d, w, q) for q, w, d in a.TABLE)
        == 220449009986438626617427683402137600
    )


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cover = prev.verify()
    terminal = {
        row
        for row in ref.rs.TERMINAL
        if not any(row[1] >= w and row[2] > d for w, d in TOP.items())
    }
    assert terminal == set(cover) | EXTRA and len(terminal) == 58
    if full:
        assert prev.signed.verify(A) == base.MAXIMUM
        primary()
        eight()
        affine()
        ref.rs.verify()
    if __package__:
        from . import extended_higher as hi
    else:
        import extended_higher as hi
    if full:
        hi.verify(A)
    for key in terminal:
        q, w, d = key
        if w == 8:
            assert q == 1
            if d == 36:
                cover[key] = prev.eight.er.prior.charge(d, 8, 188109, 120492)
            else:
                cover[key] = prev.eight.cost(d, SCHEDULES)
        elif w >= 11:
            cover[key] = hi.cost(d, w)
    assert set(cover) == terminal and min(cover.values()) > 0
    assert max(cover.values()) == cover[1, 9, 24] == base.MAXIMUM < ref.REMAINING
    assert N - A + 1 == 351359325
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="recompute all primary and terminal counts including residual census",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
