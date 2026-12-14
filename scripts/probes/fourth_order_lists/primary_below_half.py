"""Hermite primary and W cofactor reduction at 723000000. See primary-below-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_below_half.py")


from fractions import Fraction as F
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import active_products as ap
    from . import isolated_low, sixteen_base
else:
    import active_products as ap
    import isolated_low
    import sixteen_base

ep = ap.ep
hl, pc = ep.hl, ep.pc
K, N, D, B = ep.k, ep.N, ep.D, ep.BUDGET
A = 723000000
G = A - D + 4
SPEC = (2560, 1895, 3427, 345, 12057)
M, Y, X, _, _ = SPEC
ELL = 39
V = 2 * X // ELL
L_ROW = (480000, 353662, 645846, 66060, 2264404)
T_ROW = (480000, 350162, 645846, 66060, 2265404)
Q_ROW = (480000, 349056, 645816, 52878, 2265006)
X_ROW = (480000, 349056, 646316, 56878, 2269006)
SURPLUS = {
    L_ROW: 15936774225246631744595026345433569218,
    T_ROW: 15268464730640080994419128650888477757,
    Q_ROW: 14520639431881534292085754355715296706,
    X_ROW: 14829870502519734954601651624400525978,
}
W_SPEC = tuple(map(max, zip(*SURPLUS)))
BETA = F(K * N, A)
K2 = 1 + 2 * BETA + 4 * BETA**2
GRAPH = ep.GRAPH
DISCARDED = 1965649119314279863359861636263569512
SECTION = (100000000, 60000000)
TOP = {
    (q, w): d
    for q, ds in [(1, (31, 29, 27, 24, 21, 17, 11, 4)), (2, (20, 16, 11, 4))]
    for w, d in enumerate(ds, 4 * q)
}
LOW = {(1, 8): 17, (1, 9): 11, (1, 10): 8, (2, 8): 12, (2, 9): 11}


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
    row = (T_ROW if w == 10 else L_ROW) if q == 1 else X_ROW
    grade = 40 - 3 * (w - 8) if q == 2 else 0
    lower = threshold(d, w, q, grade=grade, row=row)
    assert 4 * lower > D
    lower = max(lower, threshold(d, w, q, (4 * d + 1, 4), grade, row=row))
    if q == 2:
        for num, den in [(23, 2), (117, 10)]:
            if (10 * (D - 4) + w + 5 * lower) * den >= num * D:
                lower = max(lower, threshold(d, w, q, (num, den), grade, row=row))
    return ceil(lower)


EXCESS = {
    (1, 8): 169415095,
    (1, 9): 167714474,
    (1, 10): 176841000,
    (2, 8): 160067680,
    (2, 9): 171726172,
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
        186129093,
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
    assert X * D < cost // (z - 1) + 1 < limit == 1844985912055
    assert z - cost // limit == 2740624859
    for d, w, rank in ((69, 4, 663712668), (8, 32, 875776765)):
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
        (1, 4, 1, 62663493),
        (3, 12, 2, 186447801),
        (4, 12, 1, 187619651),
        (34, 4, 1, 186272026),
    ]:
        assert ceil(F(M * A * z - cost, ep.mass(SPEC, 1, d, w, q)[2])) == target
        assert target > (4 if d == 1 else G)
    print("primary rank", z - cost // limit, "caps", 68, 31, 7, flush=True)


def lead(d, w):
    return pc.vol(3, d, w + 1) * (4 * ep.L3**3 + K2) + pc.vol(2, d, w + 1) * K2


def preliminary():
    """Reduced threefold and first contact cut. All constants are local to this profile."""
    assert 2 * ELL * X * K2 <= GRAPH and (2 * X + 2 * V * 2 * X) * BETA**2 < K**3
    assert V >= 68 and 2 * X < K - 2600 and ep.L3 == K + 80
    vals = []
    checks = 0
    for w in (0, *range(4, 32)):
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
            value += lead(68, w) + ep.phi(68, w, X + 68, Y + w) * (GRAPH + K2)
        vals.append((ceil(value), w))
    assert checks == 114748
    assert max(vals) == (694916143862353171136849240479230056, 0)
    cap = ep.phi(33, 11, W_SPEC[2], W_SPEC[1]) * GRAPH
    assert max(vals)[0] + ceil(cap) == DISCARDED
    assert 2 * ELL * DISCARDED < B * 2**128 and max(W_SPEC[1:3]) < K - 2600
    assert B + 1 - DISCARDED == 152129538502644376565462292890637954974 > N * N
    print("preliminary", max(vals), "W charge", ceil(cap), flush=True)


def w_tests():
    assert 3 * G > D and W_SPEC == (480000, 353662, 646316, 66060, 2269006)
    assert all(row[0] == W_SPEC[0] for row in SURPLUS)
    for (q, w), top in TOP.items():
        row = (T_ROW if w == 10 else L_ROW) if q == 1 else (Q_ROW if w == 8 else X_ROW)
        d = top + 1
        assert threshold(d, w, q, (3 * d + 1, 3), row=row) > G, (q, w, d)
    eta = isolated_low.ci.fi.gamma(A, D) + 8
    assert eta == 132667930 and N * N >= N * (A - D)
    for w, target in enumerate([138077900, 153908946, 168340960, 183333865], 8):
        d = w // 3
        assert 3 * d + 2 >= w > 3 * (d - 1) + 2
        lower = threshold(d, w, 2, row=X_ROW)
        assert ceil(lower) == target and lower > eta
        # sigma + w-8 >= 10 forces an ordinate exponent >= 18-w.
        assert (18 - w) + 2 == 20 - w and 3 * (20 - w) + 4 == 40 - 3 * (w - 8)
    assert TOP[2, 11] < 9
    assert ceil(threshold(10, 10, 2, grade=34, row=X_ROW)) == 182719871
    assert ceil(threshold(10, 10, 2, (23, 2), 34, row=X_ROW)) == 185763756
    assert excess(10, 10, 2) == 186193868 > G
    for key, lo in LOW.items():
        q, w = key
        value = excess(lo, w, q)
        print("terminal q w d", q, w, lo, TOP[key], "excess", value, flush=True)
        assert value == EXCESS[key]


def isolated():
    def graph(d, w, q=1):
        return isolated_low.graph(d, w, q) * (K + 4) ** 4

    low = {
        (d, w): graph(d, w)
        for w in range(4, 8)
        for d in range((w + 3) // 4, TOP[1, w] + 1)
    }
    split = max(
        val + val2
        for (d, w), val in low.items()
        for (i, j), val2 in low.items()
        if w + j <= 11 and d + i <= TOP[2, w + j]
    )
    assert DISCARDED + ceil(split) == 21482339748443051082467859955478367288 < B
    # These four bounds apply to any smaller total degree at fixed weight.
    paired = max(
        sixteen_base.test(d, w)[3] for d, w in ((30, 7), (16, 8), (10, 9), (7, 10))
    )
    assert max(v for (d, w), v in low.items() if w <= 6) < paired
    high = ceil(graph(4, 11))
    assert high + DISCARDED == 27779442181767729253757694170330403048
    assert (
        max(paired, high, ceil(split)) + DISCARDED
        == 145359582759600281199703239634715861435
        < B
    )
    print("isolated or split", max(paired, high, ceil(split)) + DISCARDED)


def terminal_budget():
    assert max(SECTION) < K - 2600
    for w, d in ((8, 21), (9, 17), (10, 11), (11, 12)):
        assert max(TOP[q, w] for q in (1, 2)) <= d
        cost = DISCARDED + ceil(ep.phi(d, w, *SECTION) * GRAPH) + EXCEPTIONS
        print("proper section weight", w, "ceiling", cost)
        assert (
            cost
            == {
                8: 57366585493574375819779560474630416488,
                9: 62985804167216346336665733242203749822,
                10: 52540852352606589683758380281634860933,
                11: 74013791613743363929012563953670416488,
            }[w]
            < B
        )


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    primary()
    preliminary()
    w_tests()
    isolated()
    terminal_budget()
    assert len(TERMINAL) == 31
    assert set(EXCESS) == set(LOW)
    assert TOP[1, 7] <= 30 and TOP[1, 11] <= 4
    assert LOW == {(1, 8): 17, (1, 9): 11, (1, 10): 8, (2, 8): 12, (2, 9): 11}


if __name__ == "__main__":
    verify()
