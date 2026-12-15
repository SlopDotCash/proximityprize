"""Recompute the four low-rate profiles using triangular ranks and moments."""

import argparse
from unittest.mock import patch

if __package__:
    from . import separant_caps as sep
    from . import tangent_caps as tan
    from .triangular_count import I, LinearForm, count, rank
else:
    import separant_caps as sep
    import tangent_caps as tan
    from triangular_count import I, LinearForm, count, rank


def dimensions(board, tilts=()):
    W, V, c = board.W, board.v, board.c
    b, i, j, a, r, q = (LinearForm(e + (0,)) for e in I)
    x = i + j + a + r
    t = x + b
    p = i + 2 * j + 3 * a + 4 * r
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, max(V, W, 1))]
    cuts = [t - V, p - W] + [al * t + be * x - limit for al, be, limit in tilts]
    return tuple(count(box, cuts + [q - y]) for y in (1, t, p))


def board(m, W, V, c):
    b = tan.cr.tq.Board(m, W, V, c)
    base, saved, b.r = rank(m, W, V, c)
    b.audit = {"support": (m, W, V, c), "rank": b.r, "baseline": base, "savings": saved}
    return b


def clipped(b, tilts):
    return (*dimensions(b, tilts), rank(b.m, b.W, b.v, b.c, tilts)[2])


def replay():
    with (
        patch.object(tan.tc.cc, "board", board),
        patch.object(tan.tc, "moments", dimensions),
        patch.object(tan.cr, "counts", clipped),
    ):
        for module in (tan, sep):
            for row in module.PROFILES:
                d, A = row[:2]
                out = module.certify(*row)
                expected = {
                    (8, 312505147): (298, 151695931890711028436763258897218885325),
                    (8, 312360050): (344, 153361489027220016611852633941351423581),
                    (16, 206116160): (531, 153705165569418744118753781516858837283),
                    (16, 205994970): (643, 148561193694505522621617210273659617953),
                }
                assert expected[d, A] == (
                    out["charges"]["cells"],
                    out["charges"]["ceiling"],
                )
                D = 2**30 // d - 1
                M = out["primary"]["delta_cap"]
                h = row[4][0]
                me, We = row[3][:2]
                earlymin = me * A - h * (M + 2 * (A - D + 4) - 1) - D * (me + We - 1)
                assert earlymin >= me
                print("shifted active margin", earlymin)
                print(
                    module.__name__,
                    d,
                    A,
                    out["charges"]["ceiling"],
                    out["charges"]["cells"],
                    flush=True,
                )
                for stage in ("primary", "early", "late"):
                    audit = out[stage]
                    m, W, V, c = audit["support"]
                    margin = audit.get("L", m * A) - V * (2**30 // d - 1)
                    assert margin >= m
                    print(
                        stage,
                        m,
                        W,
                        V,
                        c,
                        audit["rank"],
                        margin,
                        audit.get("contact", audit.get("surplus")),
                        flush=True,
                    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
