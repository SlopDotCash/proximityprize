"""Quarter-rate deletion after shifting part of each discriminant charge to hits."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: shifted_quarter.py")


from fractions import Fraction as F
from functools import cache
from math import ceil

if __package__:
    from . import weighted_quarter as wq
else:
    import weighted_quarter as wq

tq, tc = wq.tq, wq.tc
D, N = tq.D, tq.N
A = 474345141
G = A - D + 4
LATE = (24000000, 23395200, 42410400, 3946800, 115728000)
FINAL = (151800000, 148398740, 268280960, 24988510, 733030460)
SPECIALS = tuple((d, 12, 2) for d in range(17, 22))
TESTS = tuple(cell for cell in tq.STAGES[2][1] if cell != (18, 12, 2))
STAGES = (*tq.STAGES[:2], (LATE, TESTS), (FINAL, (tq.SPECIAL,)))


@cache
def data(s):
    m, W, v, c, _ = s
    z, p, u, R = tq.counts(s)
    assert 0 < R <= m * z and 0 < p <= v * z and 0 < u <= W * z and 0 < 4 * c <= W
    return z, p, u, R


def surplus(s, a):
    z, p, u, R = data(s)
    return s[0] * a * z - D * p + u - N * R


def late_support(cell):
    c = {(23, 11, 2): 3890000, (12, 13, 2): 4000000}.get(
        cell, 3336000 if cell[2] == 3 else LATE[3]
    )
    return (*LATE[:3], c, LATE[4])


def late_loss(s, cell, A, *, grade=None, saving=0, excess=0):
    m, W, v, c, C = s
    d, w, q = cell
    gamma = A - D + 4 - saving
    assert saving >= 0
    num, den = (23, 30) if not saving and cell in ((23, 11, 2), (12, 13, 2)) else (3, 4)
    if excess:
        assert cell == (23, 11, 2) and excess > 0 and not saving
        num, den = 8, 9
    assert 0 < num * D <= den * (gamma + excess) and 0 < gamma < D
    mu = 20 if cell == (12, 13, 2) else d
    assert mu <= max(d, 5 * ((w - q + 2) // 3))
    if grade is not None:
        assert grade >= d
        mu = grade
    a, b, h, r, f, j = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = b + h + r + f
    t = a + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // q))]
    B = den * (m * A + W + gamma - 1) // D
    cuts = [
        t + d * j - v,
        b + 2 * h + 3 * r + 4 * f + w * j - W,
        f + q * j - c,
        t + 4 * x + mu * j - C,
        den * t + (den * d + num) * j - B,
    ]
    return gamma * tc.count(box, cuts, k=100003)


def ordinary(s, tests, a):
    if s != LATE:
        return tq.ordinary(s, tests, a)
    assert tests == TESTS and len(tests) == 14
    # Cubics first. Thus the (12,13,2) comparison is used only at last degree two.
    rows = []
    for cell in sorted(tests, key=lambda c: -c[2]):
        s = late_support(cell)
        margin = surplus(s, a) - late_loss(s, cell, a)
        print("Late", cell, margin)
        rows.append((margin, *cell))
    assert min(rows)[0] > 0
    return {"tests": len(rows), "weakest": min(rows)}


def stages():
    cells, rep = tq.initial_stages(A, STAGES, test=ordinary, final_cells=SPECIALS)
    print(
        "primary",
        rep["primary"]["margin"],
        "tests",
        [x["weakest"] for x in rep["auxiliary"]],
    )
    print("limits", rep["limits"])
    assert len(cells) == 605
    for cell in SPECIALS:
        cells.remove(cell)
    costs = tq.charges(cells, rep["limits"], A, exceptions=14, stages=STAGES)
    assert costs["cells"] == 600 and costs["guards"] == 84660
    print("cost", [(u["cell"], u["ceiling"]) for u in costs["maxima"]], costs["slack"])


def parameters(r):
    # vertical multiplier, contact allowance, shift, charge per nonlinear degree, slope
    if r in (4, 6):
        lam = 2 if r == 4 else 3
        return lam, F(0), F(1, 2), F(lam * D, 2), lam
    phi = r - (4 if r == 5 else 5 if r < 10 else 6) - F(3, 8)
    return F(19, 8), phi, F(1, 4), F(N, 2), 3


def adapted(d, L, E, *, agreements=None):
    if agreements is None:
        agreements = A
    gamma = agreements - D + 4
    m, W, v, c, C = FINAL
    z, _, _, R = data(FINAL)
    cell = (d, 12, 2)
    assert d in (17, 18) and (d == 17 or E < D)
    assert (
        L % 8 == 0
        and 0 < E < 2 * D
        and L * ((d + 2) * D + gamma) + m * agreements + W < tq.BUDGET
    )
    v0 = min(v, (m * agreements - E) // D)
    assert min(v0 - d * L, W - 12 * L, c - 2 * L, C - (d + 48) * L) > 0
    y, i, j, a, f, step = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = i + j + a + f
    t = y + x
    box = [(0, v0), (0, W), (0, W), (0, W), (0, c), (1, L)]
    cuts = [
        t + d * step - v0,
        i + 2 * j + 3 * a + 4 * f + 12 * step - W,
        f + 2 * step - c,
        t + 4 * x + (d + 48) * step - C,
    ]
    lower = F(tc.count(box, cuts, k=100003), L)

    def rank(h):
        assert int(L * h) == L * h
        return tq.counts((m + int(L * h), W, v, c, C))[-1]

    rmax = rank(d + 12)

    @cache
    def loss(mu, e=0, O=0):
        return tq.loss(FINAL, agreements, mu, offset=O, excess=e, cell=cell)

    S = surplus(FINAL, agreements)
    direct = S - loss(20, E)
    print("excess", d, direct, "average", lower)
    assert direct > 0
    checks = []
    for r in range(4, 13):
        h = d - r
        lam, phi, shift, base, slope = parameters(r)
        fixed, per_degree = ceil(phi * agreements), ceil(shift * agreements)
        assert fixed + E <= r * D - 12 and per_degree <= D
        mu = min(5 * r, 25)
        bound = h * (1 - shift)
        r1 = rank(bound)
        rho = F(r1 - R, L * bound)
        sigma = F(rmax - r1, L * (d + 12 - bound))
        assert 0 < rho <= sigma <= z
        cost = fixed + per_degree * h
        eff = lower - (loss(mu, 0, D) - loss(mu)) / D
        assert 0 < eff <= lower
        excess = max(slope * rho, lam * sigma, eff)
        debit = max(base * rho, D * excess - per_degree * eff)
        for e in (0, E):
            gain = d * D - 12 + gamma + e - cost
            assert gain > 0
            margin = (
                S - loss(mu, e, L * gain) + L * (gain * lower - debit * h - excess * e)
            )
            print("adaptive", d, r, e, int(margin / (m * z)), margin)
            checks.append((margin, r, e))
    assert len(checks) == 18 and min(checks)[0] > 0
    print("weakest", d, min(checks))


def verify():
    wq.local_checks()
    stages()
    cell = (23, 11, 2)
    s = late_support(cell)
    previous = surplus(s, A - 1) - late_loss(s, cell, A - 1)
    assert previous == -301729847411637175651854749676333539070633
    print("Late at A-1", previous)
    adapted(18, 50400, 110000000)
    adapted(17, 84000, 370000000)
    print("agreements", A, "first failure at least", N - A + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
