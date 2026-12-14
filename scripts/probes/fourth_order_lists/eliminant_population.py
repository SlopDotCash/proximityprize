"""Population bounds for eliminant-population.md. Run with assertions enabled."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eliminant_population.py")


from fractions import Fraction as F
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import critical_product as cp
    from . import primary_cylinder as pc
else:
    import critical_product as cp
    import primary_cylinder as pc

hl = cp.hl
D, A, N = cp.D, cp.A, hl.N
k = D + 1
M, Y, X, C, H = 2990, 2189, 4028, 406, 14106
ELL = 27
V = 2 * X // ELL
B = F(k * N, A)
K2 = 1 + 2 * B + 4 * B**2
L3 = k + 80
GRAPH = F(8, 3) * L3**3
BUDGET = pc.tc.BUDGET
E_CAPS = ((113031, 45073), (440000, 240000))
DEGREES = dict(
    enumerate((64, 62, 60, 59, 57, 55, 53, 50, 48, 45, 42, 39, 35, 31, 25, 19, 12), 4)
)
CONTACTS = {
    (1, 4, 1): 36340000,
    (15, 8, 1): 88445179,
    (16, 8, 1): 90074328,
    (10, 9, 1): 89685228,
    (12, 8, 2): 84953212,
    (17, 8, 2): 92673869,
    (5, 20, 5): 185022741,
}


def mass(spec, ell, d, w, q):
    """Sum the shifted supports from layer ell, also returning its first term."""
    _, W, v, c, h = spec
    mu = max(3 * d, 5 * ((w + 3) // 4))
    last = min(v // d, W // w, c // q, h // mu)
    assert last >= ell
    b, i, j, a, r, l = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = i + j + a + r
    t = x + b
    box = [(0, v), (0, W), (0, W), (0, W), (0, c)]
    cuts = [
        t + l * d - v,
        i + 2 * j + 3 * a + 4 * r + w * l - W,
        r + q * l - c,
        3 * t + 2 * x + mu * l - h,
    ]

    def size(end):
        bounds = box + [(ell, end)]
        value = hl.count(bounds, cuts, k=100003)
        assert value == hl.count(bounds, cuts, k=100019)
        return value

    return last, size(ell), size(last)


def source(spec):
    m, W, v, c, h = spec
    tilt = ((3, 2, h),)
    z, total, weight = hl.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)
    rank = hl.rank(m, W, v, c, tilt)[2]
    assert rank == hl.rank(m, W, v, c, tilt, k=100003)[2]
    cost = D * total - weight + N * rank
    surplus = m * A * z - cost
    if m == M:
        assert (z, rank, cost) == (
            122746319147049,
            97101912982909900,
            264489051667855440191737928,
        )
        bonus = (ELL - 1) * cp.GAMMA // 6
        cutoff = M * A - (ELL - 1) * cp.GAMMA + bonus
        assert cutoff == 2154768869651 and z - cost // cutoff == 415680060
        for d, w, expected in ((130, 4, 130968118), (15, 60, 20985331)):
            last, first, total = mass(spec, ELL, d, w, 1)
            rem = M * A - last * cp.GAMMA
            assert 0 < rem <= cutoff
            num = cutoff * z - cost - bonus * first - cp.GAMMA * total
            den = (
                bonus
                + cp.GAMMA * sum(1 + j // ELL for j in range(ELL - 1, last))
                + rem * (1 + last // ELL)
            )
            assert -(-num // den) == expected > 0
            print("layer exclusion", d, w, expected)
    else:
        assert (z, cost) == (hl.Z, hl.COST)
        for w, d in [(21, 6), *((w, cap + 1) for w, cap in DEGREES.items())]:
            assert surplus > cp.GAMMA * mass(spec, 1, d, w, 1)[2]
    return {cell: ceil(F(surplus, mass(spec, 1, *cell)[2])) for cell in CONTACTS}


def lead(d, w):
    return pc.vol(3, d, w + 1) * (4 * L3**3 + K2) + pc.vol(2, d, w + 1) * K2


def phi(d, w, a, b):
    assert d >= w + 1
    return F(pc.phi288(d, w + 1, d, w, a, b), 288)


def reduced(y):
    """Largest mixed degree per weight unit, normalized by guaranteed length."""
    T = 2 * y // ELL
    largest = F()
    checks = 0
    for r in range(ELL):
        z = min(r, ELL - r)
        for j in range(4, T + 1):
            if r * j > y:
                break
            lo = (j + 3) // 4
            hi = min(V, X // r) if r else V
            assert lo <= hi
            for i in (lo, hi):
                a = 2 * (X - r * i) + z * (i - 1)
                b = 2 * (y - r * j) + z * (j - 4)
                assert min(a, b) >= 0
                value = pc.phi288(max(i, j + 1), j + 1, i, j, a, b)
                largest = max(largest, F(value, 288 * 2 * (ELL - r) * j))
                checks += 1
    # A component where the multiplicity condition fails generically
    # instead uses a proper primary partial cut without a length discount.
    assert 2 * ELL * X * K2 <= GRAPH
    return lead(V, T) + largest * T * (GRAPH + K2), largest, checks


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (N, D, A) == (2**30, 2**29 - 1, 722000000)
    assert BUDGET == 154095187621958656428822154526901524485
    assert V == 298 and 6 * A >= N and 10 * (A - k) >= N and k > 10000
    assert max(k + 1300, M * A + 5, ELL * 2 * X, 36**5 * X) < BUDGET
    assert max(440000, 240000, 2 * X, 2 * Y) < k - 2600
    assert (2 * X + 2 * V * 2 * X) * B**2 < k**3
    old = source((hl.M, hl.W, hl.V, hl.C, hl.H))
    new = source((M, Y, X, C, H))
    assert {key: max(old[key], new[key]) for key in CONTACTS} == CONTACTS
    print("contact excesses", CONTACTS)
    small = pc.vol(4, X, Y) * K2
    counts = {caps: [] for caps in E_CAPS}
    checks = 0
    for w in (0, *range(4, 60)):
        y = Y - ELL * w
        assert y >= 4 * ELL
        low, ratio, nchecks = reduced(y)
        checks += nchecks
        high = 0
        if w:
            # For each H cut by the maximizing Hasse partial times G0/H.
            high = lead(129, w) + phi(129, w, X + 129, Y + w) * (GRAPH + K2)
        for caps in E_CAPS:
            extra, j = max(
                [(0, 0)]
                + [
                    (phi(max(d, j + 1), j, *caps) * GRAPH, j)
                    for j, d in DEGREES.items()
                    if j == w or j <= w - 4
                ]
            )
            total = small + low + high + extra
            assert total * 2 * ELL < BUDGET * 2**128
            counts[caps].append((total, w, j))
        if w in (0, 4, 20, 59):
            print("weight", w, "maximum per unit", ratio, "outside", ceil(low + small))
    isolated = F(164875, 72) * k**4 - F(6335, 12) * (k - 3) ** 4
    assert checks == 253866
    assert ceil(isolated) == 146382387859853961968721180274184786395
    assert ceil(max(counts[E_CAPS[0]][1:])[0]) == 6151643327401299997273036815744444725
    assert ceil(max(counts[E_CAPS[1]][1:])[0]) == 7148230216380740216501650389185152074
    print("checks", checks)
    for caps, rows in counts.items():
        assert ceil(max(rows)[0]) == 7362021094813369855567540984479146923
        assert ceil(max(rows)[0] + isolated) == 153744408954667331824288721258663933318
        for start in (0, 1, 5):
            total, w, j = max(rows[start:])
            assert 20 * total < BUDGET and total + isolated < BUDGET
            print(
                caps,
                start,
                ceil(total),
                w,
                j,
                "residual",
                BUDGET + 1 - ceil(total),
                "one factor",
                -(-(BUDGET + 1 - ceil(total)) // 5),
                "combined",
                ceil(total + isolated),
            )


if __name__ == "__main__":
    verify()
