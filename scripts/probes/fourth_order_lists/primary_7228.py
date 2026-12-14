"""Hermite primary and W cofactor reduction at 722800000. See primary-7228.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_7228.py")


from fractions import Fraction as F
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import active_products as ap
    from . import isolated_low, sixteen_base
    from . import squarefree_layers_half as sq
else:
    import active_products as ap
    import isolated_low
    import sixteen_base
    import squarefree_layers_half as sq

ep = ap.ep
hl, pc = ep.hl, ep.pc
K, N, D, B = ep.k, ep.N, ep.D, ep.BUDGET
A = 722800000
G = A - D + 4
SPEC = (2560, 1895, 3427, 345, 12057)
M, Y, X, _, _ = SPEC
ELL = 35
V = 2 * X // ELL
L_ROW = (480000, 353662, 645846, 66060, 2264404)
X_ROW = (480000, 349056, 646316, 56878, 2269006)
SURPLUS = {
    L_ROW: 14664878997367864932921109897433569218,
    X_ROW: 13628900852743279752231881704400525978,
}
W_SPEC = tuple(map(max, zip(*SURPLUS)))
BETA = F(K * N, A)
K2 = 1 + 2 * BETA + 4 * BETA**2
GRAPH = ep.GRAPH
DISCARDED = 2901378062798193756418130221411523428
SECTION = (100000000, 60000000)
TOP = {
    (q, w): d
    for q, caps in [(1, (35, 33, 31, 28, 25, 22, 18, 12, 4)), (2, (25, 22, 17, 11, 4))]
    for w, d in enumerate(caps, 4 * q)
}
LOW = {
    (1, 8): 17,
    (1, 9): 11,
    (1, 10): 8,
    (1, 11): 7,
    (2, 9): 11,
    (2, 10): 10,
    (2, 11): 9,
}


@cache
def source(spec):
    m, w, v, c, h = spec
    assert v >= w >= 4 * c > 0 and h >= 3 * v and m * A + 5 < B
    tilt = ((3, 2, h),)
    z, p, u = hl.dimensions(SimpleNamespace(W=w, v=v, c=c), tilt)
    r = hl.rank(m, w, v, c, tilt)[2]
    assert r == hl.rank(m, w, v, c, tilt, k=100003)[2]
    return z, p, u, r, D * p - u + N * r


@cache
def threshold(d, w, q, slope=None, grade=0, *, row):
    """Necessary W spacing for fixed last degree and the given lower bounds."""
    m, weight, v, c, h = row
    grade = max(grade, 3 * d, 5 * ((w + 3) // 4), 5 * ((w - q + 2) // 3))
    end = min(v // d, weight // w, c // q, h // grade)
    b, i, j, a, r, l = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = i + j + a + r
    t = b + x
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * a + 4 * r + w * l - weight,
        3 * t + 2 * x + grade * l - h,
        r + q * l - c,
    ]
    if slope:
        num, den = slope
        cuts.append(den * t + num * l - ((m * A + weight + G) * den // D))
    box = [(0, v), (0, weight), (0, weight), (0, weight), (0, c), (1, end)]
    count = hl.count(box, cuts)
    assert count == hl.count(box, cuts, k=100003) > 0
    z, _, _, _, cost = source(row)
    assert m * A * z - cost == SURPLUS[row]
    return F(m * A * z - cost, count)


def excess(d, w, q):
    row = L_ROW if q == 1 else X_ROW
    grade = 40 - 3 * (w - 8) if q == 2 else 0
    lower = threshold(d, w, q, grade=grade, row=row)
    assert 5 * lower > D
    lower = max(lower, threshold(d, w, q, (5 * d + 1, 5), grade, row=row))
    if q == 2:
        for num, den in [(11, 1), (34, 3), (23, 2), (117, 10)]:
            if (10 * (D - 4) + w + 5 * lower) * den >= num * D:
                lower = max(lower, threshold(d, w, q, (num, den), grade, row=row))
    return ceil(lower)


EXCESS = {
    (1, 8): 155812347,
    (1, 9): 154269990,
    (1, 10): 162282192,
    (1, 11): 174874021,
    (2, 9): 157550187,
    (2, 10): 170776147,
    (2, 11): 184621302,
}
EXCEPTIONS = N**2
TERMINAL = frozenset(
    (q, w, d) for (q, w), lo in LOW.items() for d in range(lo, TOP[q, w] + 1)
)


def primary():
    assert (K, N, D, G, B) == (
        2**29,
        2**30,
        536870911,
        185929093,
        154095187621958656428822154526901524485,
    )
    assert D < A < N and 6 * A >= N and 10 * (A - K) >= N and 0 < A - D < N // 4
    assert N * N - 14 >= N * (A - D) and 150 * A + 300 * K * N < N * N * A
    assert 4 <= ELL <= M and ELL**3 <= 54 * (ELL - 3) ** 2
    assert (
        max(
            X * D,
            36**5 * X,
            ELL * (10 * X + 47 * Y),
            3 * (K + 1) * (X + 1),
            N,
            K + 1300,
        )
        < B
    )
    z, p, u, r, cost = source(SPEC)
    assert (z, p, u, r, cost) == (
        58418264879739,
        121274858134359064,
        87086329008051764,
        39736624634506609,
        107775819295561241770450356,
    )
    bonus = (ELL - 1) * G // 6
    limit = M * A - (ELL - 1) * G + bonus
    assert X * D < cost // (z - 1) + 1 < limit == 1845100009031
    assert z - cost // limit == 6352913969
    for d, w, rank in ((76, 4, 2406392385), (9, 36, 2767940418)):
        last, first, total = ep.mass(SPEC, ELL, d, w, 1)
        rem = M * A - last * G
        assert 0 < rem <= limit
        num = limit * z - cost - bonus * first - G * total
        den = (
            bonus
            + G * sum(1 + j // ELL for j in range(ELL - 1, last))
            + rem * (1 + last // ELL)
        )
        assert ceil(F(num, den)) == rank > 0
    for d, w, q, target in [
        (1, 4, 1, 57298902),
        (4, 13, 2, 186262334),
        (5, 13, 1, 187383015),
        (38, 4, 1, 187096623),
    ]:
        assert ceil(F(M * A * z - cost, ep.mass(SPEC, 1, d, w, q)[2])) == target
        assert target > (4 if d == 1 else G)
    print("primary rank", z - cost // limit, "caps", 75, 35, 8, flush=True)


def lead(d, w):
    return pc.vol(3, d, w + 1) * (4 * ep.L3**3 + K2) + pc.vol(2, d, w + 1) * K2


def preliminary():
    """Reduced threefold and first contact cut. All constants are local to this profile."""
    assert 2 * ELL * X * K2 <= GRAPH and (2 * X + 2 * V * 2 * X) * BETA**2 < K**3
    assert V >= 75 and 2 * X < K - 2600 and ep.L3 == K + 80
    vals = []
    checks = 0
    for w in (0, *range(4, 36)):
        y = Y - ELL * w
        t = 2 * y // ELL
        assert 4 * ELL <= y <= X and t + 1 <= V
        unit = F(0)
        for r in range(ELL):
            z = min(r, ELL - r)
            for j in range(4, t + 1):
                if r * j > y:
                    break
                low = (j + 3) // 4
                high = min(V, X // r) if r else V
                assert low <= high
                for i in (low, high):
                    a = 2 * (X - r * i) + z * (i - 1)
                    b = 2 * (y - r * j) + z * (j - 4)
                    assert min(a, b) >= 0 and max(a, b) <= 2 * X
                    num = pc.phi288(max(i, j + 1), j + 1, i, j, a, b)
                    unit = max(unit, F(num, 288 * 2 * (ELL - r) * j))
                    checks += 1
        value = pc.vol(4, X, y) * K2 + lead(V, t) + t * unit * (GRAPH + K2)
        if w:
            value += lead(75, w) + ep.phi(75, w, X + 75, Y + w) * (GRAPH + K2)
        vals.append((ceil(value), w))
    assert checks == 131150
    assert max(vals) == (1079274530150445313918785591426669412, 0)
    cap = ep.phi(37, 12, W_SPEC[2], W_SPEC[1]) * GRAPH
    assert ep.phi(14, 13, W_SPEC[2], W_SPEC[1]) * GRAPH < cap
    assert max(vals)[0] + ceil(cap) == DISCARDED
    assert 2 * ELL * DISCARDED < B * 2**128 and max(W_SPEC[1:3]) < K - 2600
    assert B + 1 - DISCARDED == 151193809559160462672404024305490001058 > N * N
    print("preliminary", max(vals), "W charge", ceil(cap), flush=True)


def w_tests():
    assert 3 * G > D and W_SPEC == (480000, 353662, 646316, 66060, 2269006)
    assert all(row[0] == W_SPEC[0] for row in SURPLUS)
    assert ceil(threshold(4, 13, 1, row=L_ROW)) == 199032843 > G
    assert ceil(threshold(3, 12, 3, row=X_ROW)) == 190349418 > G
    for (q, w), top in TOP.items():
        row = L_ROW if q == 1 else X_ROW
        d = top + 1
        assert threshold(d, w, q, (3 * d + 1, 3), row=row) > G, (q, w, d)
    eta = isolated_low.ci.fi.gamma(A, D) + 8
    assert eta == 132628899 and N * N >= N * (A - D)
    for w, target in enumerate(
        [126895917, 141444915, 154708179, 168486911, 184575415], 8
    ):
        d = w // 3
        assert 3 * d + 2 >= w > 3 * (d - 1) + 2
        lower = threshold(d, w, 2, row=X_ROW)
        assert ceil(lower) == target
        if w == 8:
            assert 10 * (D - 4) + w + 5 * lower >= 11 * D
            lower = threshold(d, w, 2, (11, 1), row=X_ROW)
            assert ceil(lower) == 143376531
        assert lower > eta
    assert TOP[2, 12] < 8
    for key, lo in LOW.items():
        q, w = key
        value = excess(lo, w, q)
        assert value == EXCESS[key]
        print("terminal q w d", q, w, lo, TOP[key], "excess", value, flush=True)


def quadratic_eight():
    assert sq.A == 722000000 and A >= sq.A
    assert (sq.D, sq.N) == (D, N)
    assert 143376531 - (A - sq.A) * (TOP[2, 8] + 8) >= 93000000
    assert 3 * sq.FULL[2] <= SECTION[0] and 3 * sq.FULL[1] <= SECTION[1]
    assert TOP[2, 8] - 2 <= EXCEPTIONS
    sq.local()
    sq.comparisons()


def isolated():
    def graph(d, w, q=1):
        return isolated_low.graph(d, w, q) * (K + 4) ** 4

    low = {
        (d, w): graph(d, w)
        for w in range(4, 9)
        for d in range((w + 3) // 4, TOP[1, w] + 1)
    }
    split = max(
        val + val2
        for (d, w), val in low.items()
        for (i, j), val2 in low.items()
        if w + j <= 12 and d + i <= TOP[2, w + j]
    )
    assert DISCARDED + ceil(split) == 54697425379691423826816784899324099748 < B
    # These bounds apply to any smaller total degree at fixed weight.
    paired = max(
        sixteen_base.test(d, w)[3]
        for d, w in ((30, 7), (16, 8), (10, 9), (7, 10), (6, 11))
    )
    assert max(v for (d, w), v in low.items() if w <= 6) < paired
    high = ceil(graph(4, 12))
    assert high + DISCARDED == 29537861740910918554260699685426043908
    assert (
        max(paired, high, ceil(split)) + DISCARDED
        == 146295311703084195092761508219863815351
        < B
    )
    print("isolated or split", max(paired, high, ceil(split)) + DISCARDED)


def terminal_budget():
    assert max(SECTION) < K - 2600
    for w, d in ((8, 25), (9, 22), (10, 18), (11, 12), (12, 13)):
        assert max(TOP[q, w] for q in (1, 2)) <= d
        cost = DISCARDED + ceil(ep.phi(d, w, *SECTION) * GRAPH) + EXCEPTIONS
        print("proper section weight", w, "ceiling", cost)
        assert cost < B


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    primary()
    preliminary()
    w_tests()
    isolated()
    terminal_budget()
    quadratic_eight()
    assert len(TERMINAL) == 61
    assert TOP[1, 7] <= 30 and TOP[1, 12] <= 4
    assert LOW == {
        (1, 8): 17,
        (1, 9): 11,
        (1, 10): 8,
        (1, 11): 7,
        (2, 9): 11,
        (2, 10): 10,
        (2, 11): 9,
    }
    print("terminal size", len(TERMINAL))


if __name__ == "__main__":
    verify()
