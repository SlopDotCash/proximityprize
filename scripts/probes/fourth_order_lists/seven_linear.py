"""Weight-seven linear factors at 722 million agreements. See seven-linear.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: seven_linear.py")


from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import ceil, prod
from types import SimpleNamespace

if __package__:
    from . import linear_hit_moment as lm
    from . import residual_deletions as rd
    from . import squarefree_layers_half as sf
else:
    import linear_hit_moment as lm
    import residual_deletions as rd
    import squarefree_layers_half as sf

ep, hl = sf.ep, sf.hl
N, A, D, G = sf.N, sf.A, sf.D, sf.ap.GAMMA
K = D + 1
SPEC = (24000, 18005, 32134, 3268, 112908)
ENDS = (
    84000000,
    88100000,
    93700000,
    101400000,
    112000000,
    126500000,
    146400000,
    173700000,
    G,
)
COST = 138664327889409948728050986442255727520


def local():
    """The two length-two loss entries and the arbitrary multiplicity estimate."""
    terms = [
        e for e in product(range(8), range(4), range(3), range(2)) if lm.weight(e) <= 7
    ]
    target = (0, 0, 1, 1)
    assert [e for e in terms if lm.weight(e) == 7 and sum(e) == 2] == [target]
    for u, size in enumerate((20, 11)):
        cols = [lm.expand(f) for f in terms if lm.weight(f) >= 6 + u]
        basis = {}
        for e in terms:
            if lm.weight(e) < 7 - u:
                lm.independent(basis, [c[e] for c in cols])
        assert len(basis) == len(cols) == size
        assert not lm.independent(basis, [c[target] for c in cols])
    sf.local()


def moving():
    """All excess ranges with degree and grade drops at least 13 and 39."""
    m, W, v, c, C = SPEC
    ell = 18799
    assert 4 * c <= W <= v and C >= max(3 * v, 5 * W) and ell * A < m * N
    assert max(v, W, m + ell) < K - 2600
    tilt = ((3, 2, C),)
    z, t, u = hl.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)
    r = hl.rank(m, W, v, c, tilt)[2]
    assert r == hl.rank(m, W, v, c, tilt, k=100003)[2]
    surplus = m * A * z - D * t + u - N * r
    _, i, j, a, b, _ = (hl.LinearForm(e + (0,)) for e in hl.I)
    tuples = hl.count(
        [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)],
        [i + 2 * j + 3 * a + 4 * b - W],
    )
    layers = ep.mass(SPEC, 1, 13, 7, 1)[2]
    print("Z, rank, tuples, surplus, layers", z, r, tuples, surplus, layers)
    assert 4 < ENDS[0] and ENDS[-1] == G
    margins = [(surplus - ENDS[0] * layers) // (m * z)]
    for x, y in pairwise(ENDS):
        units = min(62000, int(10**7 * (F(x - 10, N) - F(74, 1000)) / 16))
        variance = F(units, 10**7)
        assert (
            0 < variance <= sf.CAP < F(1, 144)
            and 9 + N * (F(74, 1000) + 16 * variance) < x < y
        )
        debit = N * tuples * (9 * ell**2 * variance / 14 + F(3 * ell, 12))
        margin = surplus + (-A + int(N * ell * variance)) * z - debit - y * layers
        margins.append(margin // (m * z))
        print("range", x, y, units, margins[-1])
    assert min(margins) > 0
    print("floors", margins)


def sections(d, count):
    """Cylinder charge for count sections with the same caps."""
    _, W, v, _, _ = SPEC
    result = ceil(count * 4 * (K + 80) ** 3 * ep.phi(d, 7, v, W))
    assert result < ep.BUDGET
    return result


def volume(a, b):
    assert a >= b
    return F(b**3, 36) * (a - F(11 * b, 24))


def planes():
    for a, b, c in combinations(range(1, 19), 3):
        u, v, w = a * b * c, -(a * b + a * c + b * c), a + b + c
        assert 0 < abs(u * v * w * (b - a) * (c - a) * (c - b)) < ep.BUDGET
        for t in range(1, 19):
            assert t**3 - (u + t * v + t * t * w) == (t - a) * (t - b) * (t - c)


@cache
def direct(d):
    """Explicit transverse base points on the shifted sixth-power cover."""
    assert 13 <= d <= 52
    E = (d - 1, 4)
    caps = ((d - 1, 3), (d, 7), E, E)
    sizes = (3, 2, 1, 1)
    for (a, b), h in zip(caps, sizes, strict=True):
        assert a <= h * E[0] and b <= h * E[1] and a >= b >= 3
    # Replacements for each generator S, P, R and T under the scaled derivative.
    rewrites = (
        (0, (0, 2), (0, 0)),
        (1, (0,), (d, 8)),
        (1, (1, 3), (0, 0)),
        (2, (0,), (d - 1, 5)),
        (2, (1,), (d - 2, 1)),
        (3, (0,), (d - 1, 5)),
        (3, (1,), (d - 2, 1)),
    )
    for old, new, extra in rewrites:
        assert sum(sizes[t] for t in new) >= sizes[old] + 1
        for i in (0, 1):
            assert sum(caps[t][i] for t in new) + extra[i] <= caps[old][i] + E[i]
    assert (caps[0][0], caps[0][1] + 1) == (caps[1][0] - 1, caps[1][1] - 3) == E
    for i in (0, 1):
        assert caps[1][i] + (K - 1) * E[i] <= (K + 1) * E[i]
    assert sum(b for _, b in caps) == 18
    points = sum(
        6 * (a - b) * 36 * prod(caps[j][1] for j in range(4) if j != i)
        for i, (a, b) in enumerate(caps)
    )
    base = F(points, 6**4)
    ambient = 24 * volume(*E)
    assert base == F(164 * d - 812, 3)
    return ceil(ambient * (K + 1) ** 4 - base * (K - 2) ** 4 / 6)


@cache
def cost(d):
    """Maximum for one factor with independent tail differentials."""
    return max(direct(d), sections(d, len(ENDS)) + d - 2)


@cache
def terminal(d, w):
    if w < 7:
        return ceil(24 * volume(max(w + 1, d) - 1, w - 3) * (K + 4) ** 4)
    assert w == 7
    if d < 13:
        return ceil(rd.isolated_low.graph(d, 7, 1) * (K + 4) ** 4)
    return cost(d)


def split():
    """Remaining products under the total degree caps of residual-deletions."""
    assert rd.HIGH[7] == 53 and rd.HIGH[15] == 30
    for r, expected in enumerate((217, 8420, 36237), start=1):
        rows = []
        for ws in combinations_with_replacement(range(4, 8), r):
            if sum(ws) > 15:
                continue
            bound = rd.HIGH[sum(ws)] - 1
            for ds in product(*(range((w + 3) // 4, bound + 1) for w in ws)):
                if sum(ds) <= bound:
                    rows.append(
                        sum(terminal(d, w) for d, w in zip(ds, ws, strict=True))
                    )
        assert len(rows) == expected and max(rows) < 1750 * K**4
        print("all low, factors, cases, maximum", r, len(rows), max(rows))
    rows = []
    for w in range(4, 9):
        for d in range(24, rd.HIGH[w + 7]):
            for j in range((w + 3) // 4, rd.HIGH[w + 7] - d):
                for q in range(1, w // 4 + 1):
                    companion = ceil(rd.isolated_low.partitions(j, w, q) * (K + 4) ** 4)
                    rows.append(cost(d) + companion)
    assert len(rows) == 453 and max(rows) < 1750 * K**4
    print("with companion, cases, maximum", len(rows), max(rows))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, G) == (2**30, 722000000, 2**29 - 1, 185129093)
    assert ep.BUDGET == 154095187621958656428822154526901524485
    assert (
        6 * A >= N
        and 10 * (A - K) >= N
        and K > 10000
        and max(K + 1300, 59 * A + 4) < ep.BUDGET
    )
    local()
    moving()
    planes()
    assert all(cost(d) == direct(d) < direct(d + 1) for d in range(13, 52))
    assert cost(52) == direct(52) == COST
    assert COST + sections(52, 1) < 1750 * K**4 < ep.BUDGET
    for d in (13, 24, 30, 31, 51, 52):
        print("degree, isolated, all regular", d, cost(d), cost(d) + sections(d, 1))
    print("mixed maximum", sections(52, len(ENDS)) + 50)
    split()
    return COST


if __name__ == "__main__":
    verify()
