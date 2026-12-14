"""Translated coefficient identities and defective sites in adjacent-defect.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: adjacent_defect.py")


from fractions import Fraction as F
from itertools import product
from math import ceil

if __package__:
    from . import linear_hit_moment as lm
    from . import squarefree_layers_half as sq
else:
    import linear_hit_moment as lm
    import squarefree_layers_half as sq


ap = sq.ap
A, D, N = ap.A, ap.D, ap.N
ROWS = (
    (2, 11, 101309944, 14500000),
    (2, 24, 124845736, 40000000),
    (2, 42, 169398923, 85000000),
    (3, 15, 146030114, 20500000),
    (3, 28, 166858038, 42500000),
    (3, 34, 179042829, 54500000),
)


def local(q):
    w = 4 * q + 1
    terms = [
        e
        for e in product(*(range(w // j + 1) for j in range(1, 5)))
        if lm.weight(e) <= w
    ]
    expansion = {e: lm.expand(e) for e in terms if lm.weight(e) >= w - q - 1}
    C = (0, 0, 0, q)
    B = [((1, 2, 0, q - 1), 1), ((2, 0, 1, q - 1), 2)]
    if q >= 2:
        B.append(((0, 3, 1, q - 2), 2))
    assert all(sum(e) == q + 2 and lm.weight(e) == w for e, _ in B)
    checks = []
    for b in range(-1, q + 1):
        columns = [x for e, x in expansion.items() if lm.weight(e) >= w - q + b]

        def row(e, cols=columns):
            return [col[e] for col in cols]

        basis = {}
        for e in terms:
            if lm.weight(e) < w - 1 - b or (lm.weight(e) == w and sum(e) < q + 2):
                lm.independent(basis, row(e))
        check = [5 * x for x in row(C)]
        for e, j in B:
            check = [x - j * y for x, y in zip(check, row(e), strict=True)]
        assert not lm.independent(basis, check)
        checks.append((len(columns), len(basis)))
        # Control. The C row alone is not forced in the interior blocks.
        assert lm.independent(basis, row(C)) == (0 <= b < q)
    print("identity checks", q, checks, flush=True)


def compare(data, q, d, x, penalty):
    w = 4 * q + 1
    ratio = max(ap.layer(s, d, w, q) for s in (ap.Q, ap.W))
    assert ceil(ratio) == x
    spec = sq.FULL
    mass = ap.ep.mass(spec, 1, d, w, q)[2]
    z, t, u, rank, tuples = data
    m, l = spec[0], 15877
    left = x
    rows = []
    for _ in range(4):
        assert left <= ap.GAMMA
        const = 5 * q + penalty
        v = min(sq.CAP, (F(left - const, q * N) - F(37, 1000)) / 8)
        assert 0 < v <= sq.CAP
        cut = (m - 1) * A + int(N * l * v)
        debit = tuples * N * (F(9, 14) * l * l * v + F(6 * l, 25))
        available = cut * z - D * t + u - N * rank - debit
        right = min(ap.GAMMA, ceil(available / mass) - 1)
        assert right >= left
        sq.margin(spec, data, l, left, right * mass, length=q, constant=const)
        rows.append((right, (available - right * mass) // z))
        left = right + 1
        if left > ap.GAMMA:
            break
    assert left > ap.GAMMA
    print(
        "degree, weight, bad sites exceed, upper endpoints and margins",
        d,
        w,
        5 * penalty,
        rows,
        flush=True,
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (A, D, N) == (722000000, 536870911, 2**30)
    for q in (1, 2, 3):
        local(q)
    data = sq.counts(sq.FULL)
    for row in ROWS:
        compare(data, *row)
    assert 4 * sq.FULL[2] <= 129200 and 4 * sq.FULL[1] <= 70700


if __name__ == "__main__":
    verify()
