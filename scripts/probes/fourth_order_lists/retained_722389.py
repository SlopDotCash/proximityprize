"""Half-rate list comparison at 722389251 hits. See retained-722389.md."""

import argparse

if __package__:
    from . import tight_7224 as prior
else:
    import tight_7224 as prior

prev = prior.previous
ref = prior.ref
A, D, N = 722389251, ref.D, ref.N
P = (20000000, 14860000, 26910000, 2760000, 94120000)
T = (20000000, 14734000, 26910000, 2760000, 94278000)
# (support, slope numerator and denominator, margin)
DEGREE = {
    8: (P, 1, 3, 208714),
    9: (P, 1, 3, 1840656),
    10: ((20000000, 14818000, 26910000, 2760000, 94160000), 1, 3, 1427424),
    11: ((26000000, 19214000, 34983000, 3595800, 122605600), 19, 55, 89),
    12: (T, 1, 3, 905530),
    13: (T, 1, 3, 9977426),
}
# (first excluded increment, support, margin)
GRADE = {
    (11, 24): (22, prior.GRADE[11, 24][1], 201280),
    (11, 25): (18, prior.GRADE[11, 25][1], 55917),
    (11, 26): (14, (20000000, 14798000, 26910000, 2772000, 94032000), 348159),
    (12, 22): (11, (20000000, 14744000, 26910000, 2760000, 94160000), 32767),
}
SCHEDULES = {
    21: (
        (48134418, 0),
        (36440024, 3523),
        (23754074, 7279),
        (9994075, 11353),
        (0, 15772),
    ),
    22: (
        (45424878, 0),
        (40122902, 1600),
        (34257551, 3303),
        (27768812, 5187),
        (20594693, 7270),
        (12659420, 9574),
        (3880336, 12123),
        (0, 14942),
    ),
}
MAXIMUM = 7757159263955670273527207422825267248


def primary():
    assert (D, N, A - D + 4) == (2**29 - 1, 2**30, 185518344)
    assert ref.rs.ap.A == 722000000 and len(ref.rs.TERMINAL) == 268
    assert all(q >= 1 and w >= 8 for q, w, _ in ref.rs.TERMINAL)
    assert ref.TOP == {8: 35, 9: 33, 10: 30, 11: 26, 12: 22, 13: 21}
    assert DEGREE.keys() == ref.TOP.keys()
    cuts = [(w, ref.TOP[w] + 1) for w in DEGREE]
    remaining = {
        row
        for row in ref.rs.TERMINAL
        if not any(row[1] >= w and row[2] >= d for w, d in cuts)
    }
    assert remaining == ref.TERMINAL and len(remaining) == 55
    assert {k: v[0] - 1 for k, v in GRADE.items()} == {
        (11, 24): 21,
        (11, 25): 17,
        (11, 26): 13,
        (12, 22): 10,
    }
    for w, d in cuts:
        spec, a, b, expected = DEGREE[w]
        assert prior.margin(w, d, 0, spec, a, b, hits=A) == expected
    for (w, d), (e, spec, expected) in GRADE.items():
        assert prior.margin(w, d, e, spec, 1, 3, hits=A) == expected


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cover = prev.verify()
    if full:
        ref.rs.verify()
        primary()
        assert prev.affine.verify(A) == 220449009986438626617427683402137600
        assert (
            prev.eight.verify_at(A, 409695376, SCHEDULES, prior.EIGHT_CAP)
            == prior.EIGHT_CAP
        )
        assert prev.signed.verify(A) == MAXIMUM
        assert prev.higher.verify(A) == 2843267528633303010229784037129453612
    for key in cover:
        q, w, d = key
        if w == 8:
            cover[key] = prev.eight.cost(d, SCHEDULES)
        elif key == (1, 10, 26):
            assert key in prev.affine.TABLE
            cover[key] = prev.affine.cost(d, w, q, 2)
            assert cover[key] == 189615994407571476870283031803854848
    assert max(cover.values()) == cover[1, 9, 24] == MAXIMUM < ref.REMAINING
    assert N - A + 1 == 351352574
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="recompute residual census, degree, grade and population tests",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
