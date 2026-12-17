"""Price all grades at degree ten. Run with python3 -B scripts/probes/fourth_order_lists/priced_half.py."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: priced_half.py")


from fractions import Fraction as Q
from unittest.mock import patch

if __package__:
    from . import simultaneous_half as s
else:
    import simultaneous_half as s

A = 723197989
D, N, h, p = s.D, s.N, s.h, s.p
SP = (5120000, 3732795, 6897106, 697711, 24188730)
STEPS = 125000
ROWS = (
    (0, 600000000, 31500, 8, Q(1, 3)),
    (600000000, 1100000000, 30500, 9, Q(4, 3)),
    (1100000000, 1610000000, 29500, 9, Q(7, 3)),
)


def ten(t):
    assert h.A == p.A == t and h.gamma == p.gamma == t - D + 4 and SP == s.ten.SUPPORT
    s.b.alternate(SP, "linear")
    assert ROWS[0][0] == 0 and all(
        ROWS[i - 1][1] == ROWS[i][0] for i in range(1, len(ROWS))
    )
    h.compare(SP, (10, 9, 1, 30), ROWS[-1][1], Q(10, 3))
    scale = SP[0] * s.dimensions(*SP[1:])[0]
    results = []
    for lo, hi, b, center, slope in ROWS:
        print(
            "interval",
            lo,
            hi,
            "J,b,M,sigma",
            STEPS,
            b,
            SP[0] + center * b,
            slope,
            flush=True,
        )
        for mu in range(30, 49):
            assert 30 <= mu <= 48
            margin = s.joint(
                SP, (10, 9, 1, mu), 10, mu, STEPS, b, 0, center, lo, hi, slope
            )
            results.append((margin, mu, lo))
    margin, mu, lo = min(results)
    print("signed minimum, grade, start, floor", margin, mu, lo, margin // scale)
    return margin


def middle():
    s.middle(gap=18100000, hi=4700000000, slope=Q(109, 12))


def weight_nine():
    # Same bands as height_bands_half.py except split grades 33..36 at 34.
    a = s.height
    assert a.LINEAR == h.specs["linear"]
    assert a.p.A == h.A and h.alpha == Q(h.A, N)
    results = a.degree(12, (43, 46), 180000, a.TWELVE, Q(5, 4), Q(1, 8500))
    rows = tuple(
        (hi, width, K, (centers[0], *centers)) for hi, width, K, centers in a.ELEVEN
    )
    results += a.degree(
        11, (34, 36, 39, 42, 45, 48), 160000, rows, Q(9, 4), Q(1, 3700), tighten=True
    )
    assert len(results) == 40
    print("minimum weight nine higher degrees", min(results) // 1, flush=True)


def linear():
    s.b.alternate(SP, "linear")
    s.b.alternate((*h.specs["linear"][:4], 24055200), "linear")
    s.linear(upper=SP, bands=weight_nine, grade_ten=ten)


def replay(t):
    s.replay(t, middle_check=middle, linear_check=linear)


def upper_interval_margin(t):
    """The d=11 ordinary test on the final excess interval at this fixed slope."""
    g = t - D + 4
    sp = h.specs["linear"]
    with (
        patch.multiple(h, A=t, gamma=g, alpha=Q(t, N)),
        patch.multiple(p, A=t, gamma=g, delta=t - D),
    ):
        surplus = p.source(sp)[2]
        return surplus - h.loss(sp, (11, 9, 1, 33), 1030000000, Q(9, 4))


if __name__ == "__main__":
    replay(A)
    left, right = upper_interval_margin(A), upper_interval_margin(A - 1)
    print("fixed upper interval margin, one fewer agreement", left, right)
    assert left > 0 >= right
