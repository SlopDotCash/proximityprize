"""Exact union bounds for multiple-pole-centres.md, given the one-center estimates."""

import argparse
from fractions import Fraction as F

H = 2**22
B = 154095187621958656428822154526901524485
COUNT = 7000
U = 107 * 10**29
U5 = 3 * 10**30
POLE = 64 * 10206486516250019296066673 * H
TOP = 153417495687291830702750301731284298590
OTHER = 132526434114440420700228186687331885170
ONE = 54779658828376362611629642186336355
J = (H + 131) // 132
TAU = 1897217860294651519686881360923731712
EXCESS = 2052091486024250987208707401593346956920
ERROR = 159868837758 * 827888100757795642
MARKED = F(J * TAU + EXCESS, 512) + J * ERROR


def replay():
    """Recompute the label bounds with the arbitrary-centre histogram routines."""
    if __package__:
        from . import probe_arbitrary_pole_centres as prior
    else:
        import probe_arbitrary_pole_centres as prior
    assert (H, B, U, U5, J, TAU) == (
        prior.H,
        prior.B,
        prior.U,
        prior.U5,
        prior.J,
        prior.TAU,
    )
    assert (
        POLE == 64 * prior.qe.masks() * H and ERROR == prior.MASKS * prior.qe.fourier()
    )
    hist = prior.histograms()
    caps = prior.caps()
    key = (130, 7)
    labels = {}
    for k, costs in caps.items():
        if k[0] in (129, 130):
            tail = max((v for i, v in costs.items() if i >= 6), default=0)
            labels[k] = prior.top(hist[k], tail, J) + J * ERROR
    assert labels.pop(key) <= TOP and max(labels.values()) <= OTHER
    assert max(caps[key].values()) // 512 + ERROR == ONE
    assert max(prior.bracket(i) for i in range(7)) == EXCESS


def partition(marks, p, q, w):
    """Largest mask partition function, bounded entrywise, with z=p/q and t=1/w."""
    prev = [[1]]
    for depth in range(1, 8):
        limit = min(marks, 2 ** (depth + 1) - 2)
        curr = [[0] * (2 * depth + 1) for _ in range(limit + 1)]
        for i, left in enumerate(prev):
            for j in range(min(i + 1, limit + 1 - i)):
                # Ordered supports. The subtree upper bounds commute under exchange.
                pair = [x * y for x, y in zip(left, prev[j], strict=True)]
                for r in range(min(2, limit - i - j) + 1):
                    # Local coefficients for zero, one or two selected roots.
                    alpha = (q * w) ** 2
                    beta = p * q * w * ((2 - r) * w + r)
                    gamma = p * p * w ** (2 - r)
                    row = curr[i + j + r]
                    for a in range(2 * depth + 1):
                        v = alpha * pair[a] if a < len(pair) else 0
                        if 0 < a <= len(pair):
                            v += beta * pair[a - 1]
                        if a >= 2:
                            v += gamma * pair[a - 2]
                        row[a] = max(row[a], v)
        prev = curr
    return F(max(prev[marks]), (q * w) ** 254)


def far(marks, p, q, w, exponent):
    m = w.bit_length() - 1
    assert 0 < marks <= 254 and p >= q > 0 and w == 2**m and m > 0
    cutoff = F(exponent, m)
    assert cutoff > 1
    low = partition(marks, p, q, w) * 2**exponent * F(q, p) ** 129
    regular = F(marks * H * U + POLE, (cutoff - 1) * H)
    opposite = F(marks * H * U5 + POLE, cutoff * H)
    total = max(low + regular, (1 + F(q, p)) * low + regular + opposite)
    print("distance, low-debit bound at size 129, total", marks, int(low), int(total))
    return total


def near(lo, hi):
    # lo and hi bound the total number of ordinary disagreements, in sites.
    ordinary = TOP if lo == 0 else MARKED + F(H * ONE + hi * U + POLE, lo)
    return max(OTHER, ordinary + F(hi * U5 + POLE, 132)) + F(hi * U + POLE, 132)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--replay",
        action="store_true",
        help="also recompute the one-center label inputs",
    )
    if parser.parse_args().replay:
        replay()
    assert (256 - 4) - 132 == 120
    assert 64 * 14**2 < 135 * 127
    f119 = far(119, 5, 2, 8, 55)
    f75 = far(75, 7, 4, 16, 14)
    f60 = far(60, 13, 8, 16, 5)
    f45 = far(45, 11, 8, 16, 5)
    cases = [
        near(0, 10000) + (COUNT - 1) * f119,
        near(10000, H) + (COUNT - 1) * f119,
        near(H, 45 * H) + (COUNT - 1) * f75,
        f45 + (COUNT - 1) * f60,
    ]
    for case in cases:
        print("union bound, remaining budget", int(case), B - int(case))
        assert case < B
    print(
        "rational centers, agreements, first failure",
        COUNT,
        131 * H + 131,
        256 * H - (131 * H + 130),
    )


if __name__ == "__main__":
    verify()
