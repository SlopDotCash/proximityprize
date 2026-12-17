"""Integer replay of the four explicit inequalities in QuadraticRegular.lean."""
import argparse
from fractions import Fraction as Q
from types import SimpleNamespace

if __package__:
    from . import weighted_curvature as w
else:
    import weighted_curvature as w


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    N, D, A, scale = 2**30, 2**29 - 1, 723145000, 76698
    assert (N, D) == (w.N, w.D)
    with w.parameters(A):
        m, W, v, c, cap = w.ADAPTIVE
        assert (m, W, v, c, cap) == (96000, 69216, 129408, 9216, 453024)
        assert w.h.gamma == 186274093
        box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
        tuples = w.h.tc.count(box, [w.weight - W])
        z, total, weight, rank = w.p.gb.clipped(
            SimpleNamespace(m=m, v=v, W=W, c=c), ((3, 2, cap),)
        )
        print("tuples, jets, total, weight, rank", tuples, z, total, weight, rank)
        for lo, value in ((10, 61), (12, 47), (13, 38), (14, 31)):
            V = Q(value, 100000)
            cutoff = (m - 1) * A + int(scale * N * V)
            # layer in GradedLoss uses the slope 1/3 and counts positive levels.
            loss = w.h.loss(w.ADAPTIVE, (lo + 2, 8, 2, 3 * lo + 10),
                            slope=Q(1, 3), cutoff=cutoff)
            penalty = tuples * N * (
                9 * scale**2 * V / 14 + Q(3 * scale, 60) + Q(15, 8)
            )
            margin = cutoff * z + weight - (N * rank + penalty + loss + D * total)
            assert margin > 0
            print("degree", lo, "cutoff", cutoff, "loss", loss,
                  "exact surplus", margin, "floor per order and jet", margin // (m * z))


if __name__ == "__main__":
    main()
