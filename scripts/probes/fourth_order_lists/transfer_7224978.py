"""Transfer the 722500000 proof to 722497800 hits. See transfer-7224978.md."""

import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import combined_7225 as base
else:
    import combined_7225 as base

pr, e, s, el = base.pr, base.eight, base.signed, base.eleven
n = s.nr
D, N, K = pr.D, pr.N, pr.K
A = 722497800
G = A - D + 4
DROP = pr.A - A


def transfer():
    assert (DROP, G, N - A + 1) == (2200, 185626893, 351244025)
    assert n.A == 722000000 < A < pr.A and 3 * G > D and 10 * (A - K) > N
    assert len(pr.TERMINAL) == 36 and all(base.cost(*k) < pr.REMAINING for k in pr.TERMINAL)
    for row, margin in [(pr.L_ROW, 260971), (pr.X_ROW, 274285)]:
        z = pr.prior.source(row)[0]
        S = pr.SURPLUS[row]
        lower = (S - DROP * row[0] * z) * (pr.G + margin) // S - G
        assert lower > 0
        print("spacing floor", row, lower, flush=True)
    assert min(74367, *(v[-1] for v in base.EXTRA.values())) > DROP


def eleven(source):
    Z, S, J, L, ell = source
    for d, r in ((22, 8), (23, 3)):
        b = S // el.mass(d, 3 * d + 2 * r) - G
        assert b > 0
        print("eleven spacing", d, r, b, flush=True)
    mass = el.mass(22, 66)
    T = S + (int(N * ell * el.V) - A) * Z - N * (J * ell**2 * el.V / 2 + F(L * ell, 12))
    assert S > (G - el.U) * mass and T > G * mass
    print("eleven two intervals", S // mass - G + el.U, T // mass - G, flush=True)
    with patch.multiple(el, A=A, G=G):
        el.prices()


def signed(source):
    data = json.loads(Path(s.__file__).with_suffix(".json").read_text())
    patterns = {(r, tuple(p)) for r, p in data["signed_patterns"]}
    prices = {(r, tuple(p)): co for r, p, co in data["moment"]}
    extra = {}
    for w, d, q, r, p, lo, hi, *row in data["signed"]:
        for mu in range(lo, hi + 1):
            key = w, d, q, r, tuple(p), mu
            assert key not in extra
            extra[key] = row
    with patch.multiple(s, A=A, G=G):
        s.comparisons(patterns, extra)
        with patch.multiple(n, A=A, G=G, alpha=F(A, N), BANDS=s.tr.BANDS):
            s.moments(source, prices, patterns)


def eight():
    num, den = (F(A, N)**2).as_integer_ratio()
    e.nw.polygons.cache_clear()
    e.er.ceilings.cache_clear()
    with (
        patch.multiple(e.nw, SCALE=lcm(*range(1, 20)), LO=A, HI=A, GAP=0, Q=num, DEN=den),
        patch.multiple(e, A=A, GAMMA=G, SCHEDULES=SCHEDULES),
    ):
        m, W, v, c, j, rho = e.AFFINE[22]
        _, _, z, y, _ = e.supports(22, (m, W, v, c))
        assert 0 < rho * z < y
        threshold = 285294329 - (-DROP * (m + rho * (j - 1)) * z // (y - rho * z))
        assert threshold <= 288000000
        for row in e.DIRECT:
            d, _, sp, H, _ = row
            if H == e.M:
                e.direct(*row)
            else:
                _, _, z, y, _ = e.supports(d, sp)
                assert (A - n.A) * sp[0] * z * e.M > (288000000 - 285294329) * y * (H - e.M)
                with patch.object(e, "A", n.A):
                    e.direct(*row)
        e.weighted()
    e.nw.polygons.cache_clear()
    e.er.ceilings.cache_clear()


SCHEDULES = {
    21: ((40319143, 0), (21798814, 5544), (1709350, 11492), (0, 17944)),
    22: ((37453326, 0), (25555869, 3515), (12399298, 7335), (0, 11561)),
}


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counter = s.dp.cached_counter()
    with patch.object(s.dp.h.tc, "count", counter), patch.object(pr.hl, "count", counter):
        transfer()
        eight()
        Z, S, J, L, ell = n.setup(n.SPEC)
        source = Z, S + (A - n.A) * n.m * Z, J, L, ell
        eleven(source)
        signed(source)
    print("agreements, first failure floor", A, N - A + 1)


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    verify()
