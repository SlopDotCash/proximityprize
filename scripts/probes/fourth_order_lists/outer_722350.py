"""Primary reduction and 50 terminal cases. See outer-722350.md."""

import argparse
import json
from fractions import Fraction
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import affine_722350 as af
    from . import extended_722382 as old
    from . import extended_higher as h
else:
    import affine_722350 as af
    import extended_722382 as old
    import extended_higher as h

N, D, A, G = af.N, af.D, af.A, af.GAMMA
nr, ep = h.nr, h.ep
LIMITS = {
    8: (38, 3054098),
    9: (35, 1201822),
    10: (32, 572484),
    11: (29, 1472105),
    12: (25, 1645203),
    13: (22, 5982912),
}
ADDED = {
    (1, 8, 37): (27, 1842, 2209727),
    (1, 9, 34): (25, 1842, 1416025),
    (1, 10, 31): (24, 1842, 685848),
    (2, 10, 31): (24, 1838, 686890),
}
PENDING = {
    (q, w, d)
    for q in (1, 2)
    for w, end in ((11, 28), (12, 23))
    for d in range(22, end + 1)
}


def primary():
    assert old.ref.rs.ap.A == 722000000 and len(old.ref.rs.TERMINAL) == 268
    assert all(q >= 1 and w >= 8 for q, w, _ in old.ref.rs.TERMINAL)
    for w, (d, expected) in LIMITS.items():
        spec = old.base.DEGREE[w][0]
        assert old.prior.margin(w, d, 0, spec, 1, 3, hits=A) == expected
    assert old.prior.margin(12, 24, 7, old.base.DEGREE[12][0], 1, 3, hits=A) == 22224


def extra_affine(full):
    a, e = af.a, af.u
    assert e.COMMON == (140000, 120492, 188109, 24727)
    assert max(e.COMMON) < old.ref.K - 2600
    counter = e.er.prior.prior.sh.prices.cached_counter()
    charges = {}
    with (
        patch.object(e.wc.h.tc, "count", counter),
        patch.object(e.er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        for key, (j, rho, floor) in ADDED.items():
            q, w, d = key
            assert (e.COMMON[0] + j * rho) * N + 5 < old.ref.B
            with patch.dict(a.TABLE, {key: (j, rho)}):
                if full:
                    assert a.affine(*key, hits=A) == floor
                charges[key] = a.cost(d, w, q)
    assert max(charges.values()) == 228157263881155414054213846301708288
    return charges


def twelve():
    assert nr.A == 722000000
    L = ep.mass(nr.SPEC, 1, 24, 12, 1)[2]
    Z, S, J, K, ell = nr.setup(nr.SPEC)
    S += nr.m * (A - nr.A) * Z
    assert (L, S) == (
        5625123186781103009385646091,
        1037730983552911646371057620097078892,
    )
    U, V = 1007625, Fraction(281, 10**7)
    T = (
        S
        + (int(N * ell * V) - A) * Z
        - N * (J * ell**2 * V / 2 + Fraction(K * ell, 12))
    )
    assert 0 < V < Fraction(1, 144) and 0 < U < G
    assert (S - (G - U) * L) // (nr.m * Z) == 100 and (T - G * L) // (nr.m * Z) == 776
    data = json.loads(Path(h.signed.__file__).with_suffix(".json").read_text())
    prices = {(r, tuple(p)): co for r, p, co in data["moment"]}
    skip, _, extra = h.certificates()
    prices.update(extra)
    h.base.hh.bands(12)
    count = states = 0
    minimum = 10**12
    pairs = {
        (d, r)
        for d in range(22, 25)
        for r in range(13)
        if 3 * r + 2 >= 12 and 3 * d + 2 * r <= 78
    }
    assert pairs == {(22, 4), (22, 5), (22, 6), (23, 4)}
    with patch.multiple(nr, A=A, G=G, alpha=Fraction(A, N), BANDS=h.base.hh.BANDS):
        for d0, r in sorted(pairs):
            for p in nr.parts(d0 - r):
                assert (r, p) not in skip
                local = nr.data(r, p)
                B, Q, n = nr.row(
                    r, p, prices.get((r, p)) or nr.default(p, local), local
                )
                minimum = min(minimum, (B - 3 - N * Q * V - U) // 1)
                count += 1
                states += n
    assert (count, states, minimum) == (154, 62634, 54150938)
    print("moments, states, margin", count, states, minimum, flush=True)


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, A, G) == (2**30, 2**29 - 1, 722350000, 185479093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and 4 * max(nr.W, nr.v) < D + 1 - 2600
    if full:
        primary()
        twelve()
    cover = af.verify(full) | extra_affine(full)
    charge = ceil(ep.GRAPH * ep.phi(24, 12, 4 * nr.v, 4 * nr.W)) + 48
    assert charge == 3112045202298378966894069133947000198
    for q in (1, 2):
        cover[q, 12, 24] = charge
    live = {
        row
        for row in old.ref.rs.TERMINAL
        if not any(row[1] >= w and row[2] >= d for w, (d, _) in LIMITS.items())
    }
    assert len(live) == 68 and len(cover) == 50 and len(PENDING) == 18
    assert set(cover) | PENDING == live and set(cover).isdisjoint(PENDING)
    assert (
        min(cover.values()) > 0
        and max(cover.values()) == af.MAXIMUM < old.ref.REMAINING
    )
    print(
        "agreements, cases, exclusions, remaining",
        A,
        len(live),
        len(cover),
        len(PENDING),
    )
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="recompute primary and terminal counts, assuming the 722-million census",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
