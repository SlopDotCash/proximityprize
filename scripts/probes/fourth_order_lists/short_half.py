"""Half-rate height refinement, punctures and certificate sizes."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: short_half.py")


from fractions import Fraction as Q
from unittest.mock import patch

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h

A = 723237535
N, D, B = h.n, h.D, h.B
BANDS = (*h.BANDS[:2], (57, 457540000, Q(235, 196)))


def certify(agreements, missing):
    gamma = agreements - D + 4
    eta = h.prior.gb.ci.fi.gamma(agreements, D) + 8
    print("agreements, unused sites, gamma, eta", agreements, missing, gamma, eta)
    with (
        patch.multiple(
            h,
            A=agreements,
            gamma=gamma,
            eta=eta,
            alpha=Q(agreements, N),
            BANDS=BANDS,
            GAP=4200000,
        ),
        patch.multiple(
            h.prior, A=agreements, delta=agreements - D, gamma=gamma, eta=eta
        ),
    ):
        charge = h.prior.population(h.retained(missing))
        if not missing:
            h.adjacent()
        h.deletion(Q(9, 26))
        assert 250 * charge < 249 * B
    return charge


def depth():
    """Sampling followed by deterministic completion of the missed requirements."""
    t = A - 1
    e = N - t
    k = D + 1
    assert 0 < e < 2 * (t - k + 1) and k < t
    assert e * 749**9785 < 750 * 750**9785
    room = D - (2 * t - N)
    assert room == 164137667
    assert room * 5501**56700 < 5486 * 5502**56700
    assert (1 - Q(19, 5502)) * (1 - Q(t, N) ** 19) > Q(249, 250)
    size = 2 + 9785 + 749 + 2 + 56700 + 5485 + 18
    print("certificate depth", size, "pair depth", 2 * e - (N - k) + 1)
    assert size == 72741


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    depth()
    print("charge", certify(A, 0))
    print("punctured charge", certify(A - 1, 3))
    print("safe errors and first failure floor", N - A, N - A + 1)


if __name__ == "__main__":
    main()
