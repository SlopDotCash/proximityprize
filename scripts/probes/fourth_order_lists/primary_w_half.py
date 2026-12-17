"""Hermite primary and W cofactor reduction at 723060000. See primary-w-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_w_half.py")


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
A = 723060000
G = A - D + 4
SPEC = (2539, 1879, 3399, 342, 11958)
M, Y, X, _, _ = SPEC
ELL = 40
V = 2 * X // ELL
W_SPEC = (ap.M, *ap.W)
BETA = F(K * N, A)
K2 = 1 + 2 * BETA + 4 * BETA**2
GRAPH = ep.GRAPH
DISCARDED = 1253249968326304161902855682891385011
SECTION = (260000000, 156000000)
TOP = {
    (q, w): d
    for q, ds in [(1, (30, 28, 26, 23, 20, 16, 10, 3)), (2, (20, 15, 10, 2))]
    for w, d in enumerate(ds, 4 * q)
}
LOW = {(1, 8): 17, (1, 9): 11, (1, 10): 8, (2, 8): 12, (2, 9): 7}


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
def threshold(d, w, q, slope=None, grade=0):
    """Necessary W spacing for fixed last degree and the given lower bounds."""
    m, weight, v, c, h = W_SPEC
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
    z, _, _, _, cost = source(W_SPEC)
    assert m * A * z - cost == 252501203111469723248705397784348394
    return F(m * A * z - cost, count)


def excess(d, w, q):
    grade = 40 if (q, w) == (2, 8) else 0
    lower = threshold(d, w, q, grade=grade)
    assert 4 * lower > D
    lower = max(lower, threshold(d, w, q, (4 * d + 1, 4), grade))
    if q == 2:
        for num, den in [(11, 1), (34, 3), (23, 2), (35, 3)]:
            if (10 * (D - 4) + w + 5 * lower) * den >= num * D:
                lower = max(lower, threshold(d, w, q, (num, den), grade))
    return ceil(lower)


EXCESS = {
    (1, 8): 173448245,
    (1, 9): 171757868,
    (1, 10): 180697650,
    (2, 8): 160793497,
    (2, 9): 172528083,
}
GRADE = {
    (1, 8, 20): 69,
    (1, 8, 19): 71,
    (1, 9, 16): 53,
    (1, 9, 15): 58,
    (1, 9, 14): 59,
    (1, 10, 10): 36,
    (1, 10, 9): 41,
    (2, 8, 20): 65,
    (2, 8, 19): 69,
    (2, 9, 15): 56,
    (2, 9, 14): 58,
}


def primary():
    assert (K, N, D, G, B) == (
        2**29,
        2**30,
        536870911,
        186189093,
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
        56018360386781,
        115337249611128632,
        82803474260075166,
        37792579331206020,
        102500687252911402174529066,
    )
    bonus = (ELL - 1) * G // 6
    limit = M * A - (ELL - 1) * G + bonus
    assert X * D < cost // (z - 1) + 1 < limit == 1829798194477
    assert z - cost // limit == 878479599
    for d, w, rank in ((69, 4, 62564139), (8, 32, 78180172)):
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
        (1, 4, 1, 64249861),
        (3, 12, 2, 191176351),
        (4, 12, 1, 192375898),
        (34, 4, 1, 190945332),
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
    assert checks == 110344
    assert max(vals) == (619213078314511204338576896418187443, 0)
    cap = ep.phi(33, 11, W_SPEC[2], W_SPEC[1]) * GRAPH
    assert max(vals)[0] + ceil(cap) == DISCARDED
    assert 2 * ELL * DISCARDED < B * 2**128 and max(W_SPEC[1:3]) < K - 2600
    assert B + 1 - DISCARDED == 152841937653632352266919298844010139475 > N * N
    print("preliminary", max(vals), "W charge", ceil(cap), flush=True)


def w_tests():
    assert 3 * G > D
    for (q, w), top in TOP.items():
        d = top + 1
        assert threshold(d, w, q, (3 * d + 1, 3)) > G, (q, w, d)
    for (q, w, d), grade in GRADE.items():
        assert threshold(d, w, q, (3 * d + 1, 3), grade + 1) > G
    for w, target in ((8, 137628274), (9, 155231309), (10, 171119551)):
        d = w // 3
        assert 3 * d + 2 >= w > 3 * (d - 1) + 2
        lower = threshold(d, w, 2)
        assert ceil(lower) == target
        if w == 8:
            eta = isolated_low.ci.fi.gamma(A, D) + 8
            assert 0 < 2 * (3 * A - 4 * D + 8) <= eta == 132679554 < lower
        if w == 10:
            assert 10 * (D - 4) + w + 5 * lower > 11 * D
            assert ceil(threshold(d, w, 2, (11, 1))) == 186716712 > G
    for key, lo in LOW.items():
        q, w = key
        value = excess(lo, w, q)
        assert value == EXCESS[key]
        print("terminal q w d", q, w, lo, TOP[key], "excess", value, flush=True)


def isolated():
    def graph(d, w, q=1):
        return isolated_low.graph(d, w, q) * (K + 4) ** 4

    low = {
        (d, w): graph(d, w)
        for w in range(4, 7)
        for d in range((w + 3) // 4, TOP[1, w] + 1)
    }
    split = max(
        val + val2
        for (d, w), val in low.items()
        for (i, j), val2 in low.items()
        if w + j <= 10 and d + i <= TOP[2, w + j]
    )
    assert DISCARDED + ceil(split) == 18246484249002290926478400052883754531 < B
    # These four bounds apply to any smaller total degree at fixed weight.
    paired = max(
        sixteen_base.test(d, w)[3] for d, w in ((30, 7), (16, 8), (10, 9), (7, 10))
    )
    assert max(low.values()) < paired and DISCARDED + paired < B
    small = max(graph(d, 9, 2) for d in range(3, 7))
    assert ceil(small) + DISCARDED == 148776792709561925400948291084758939763 < B
    print("isolated or split", ceil(max(paired, small, split)) + DISCARDED)


def terminal_budget():
    assert max(SECTION) < K - 2600
    for w, d in ((8, 20), (9, 16), (10, 11)):
        assert max(TOP[q, w] for q in (1, 2)) <= d
        cost = DISCARDED + ceil(ep.phi(d, w, *SECTION) * GRAPH) + N**2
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


if __name__ == "__main__":
    verify()
