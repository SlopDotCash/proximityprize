"""Independent arithmetic for A=727650000. Run with assertions, Python 3.12.
Counts use the interpolation and quotient sums from the compression replay.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import islice, pairwise, permutations
from math import ceil

from probe_mca_polar_compression import moments, quotient

if not __debug__:
    raise RuntimeError("assertions required")
N = 1 << 30
K = N // 2
D = K - 1
P = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
B = P >> 128
A = 727650000
gap = A - D
H = 10116
V = 239
W = 104
primary = (177, V, W, 29, 59, 47, 96, 301)
short = (1000, 1356, 574, 157, 315, 259, 528, 1704)
large = (7600, 10268, 4545, 1315, 2637, 2067, 4233, 12988)
mom = {
    primary: (6386663, 903913990, 313658476, 148153924464, 29721971221),
    short: (
        5607590891,
        4491281880287,
        1543719613942,
        4170991647646899,
        819668124451492,
    ),
    large: (
        20773318724720,
        126763259745940648,
        43244366999940129,
        893011909223736743436,
        177371213644262814883,
    ),
}
rows = (
    (46, 728000, 517, 3500, 294, 768),
    (57, 636000, 760, 3900, 294, 765),
    (75, 538000, 840, 4800, 252, 750),
    (88, 490000, 930, 5200, 228, 735),
    (96, 466000, 966, 5400, 214, 725),
    (101, 453000, 983, 5450, 207, 719),
    (104, 446000, 997, 5240, 203, 714),
)
firsts = (59, 56, 53, 51, 48, 45, 42, 38, 35, 30, 25, 18, 11)
final = (37, 36, 34, 32, 30, 27, 24, 19, 13, 5)
heights = (1393, 1357, 1327, 1295, 1254, 1218, 1180, 1131, 1088, 1042)
theta = Q(K * N, A)
C1 = 2 * theta + 1
C2 = 3 * theta**2 + C1


def dim(p, h):
    n, t, r, s, u = mom[p]
    g = p[0] * A
    assert h >= p[1] and g < P
    return (h + 1) * n - t, (h + 1) * (g * n - D * t - N * r) - (g * t - D * s - N * u)


def vol(h, d, w):
    assert h >= d >= w >= 0
    return Q(w**3 * (360 * d * (2 * h - d) - 330 * h * w + 85 * w * w), 216)


@cache
def polar(*args):
    assert len(args) == 5
    for a, b, c in args:
        assert a >= b >= c >= 0
    # Average replacements of all slots of the diagonal monomials
    return Q(
        sum(
            (
                720 * a[0] * b[1]
                - 360 * a[1] * b[1]
                - 330 * a[0] * b[2]
                + 85 * a[2] * b[2]
            )
            * c[2]
            * d[2]
            * e[2]
            for a, b, c, d, e in permutations(args)
        ),
        120 * 216,
    )


def lower(s):
    j = W - s + 2
    v = 3 * j * j * (H * (2 * V - j) - V * V) + Q(7 * j**4, 8)
    return ceil(
        1000 * H + (4 * K**3 + 2 * C2) * v + 6 * C2 * H * V * j + 2 * C1 * H * V
    )


def fee(h):
    Z = H, V, 108
    Y = H + h, V + large[1], W + large[2] + 2
    t = max((x + y - 1) // y for x, y in zip(Y, Z))
    assert H * (H + h) < P and H <= h and Z[2] % 6 == 0 and Z[2] >= W + 2
    return t, ceil(100 * h + 4 * C2 * t * t * vol(*Z))


def rank(pop, V5, z, L, B0, debit=0, caps=None):
    # Tangent form of AM-GM. Choose p below the first root, slope >=0.
    assert L**2 > B0 > 0

    def slope(p):
        return 3 * p * p - 8 * p * L + 5 * B0

    a = Q(0)
    b = L
    for _ in range(60):
        c = (a + b) / 2
        if slope(c) > 0:
            a = c
        else:
            b = c
    assert slope(a) >= 0 > slope(b) and b * b < B0
    total = 0
    for i in range(1, ceil(L * z)):
        lim = z - i * debit
        if lim <= 0:
            break
        C = L * z - i
        p = min(a, max(0, L - C / lim))
        top = (lim * slope(p) + 8 * p * C) / 5
        y = V5 * top**5 / (120 * B0**4 * (B0 - p * p))
        cap = pop if caps is None else (caps[i - 1] if i <= len(caps) else 0)
        total += min(pop, int(y), cap)
    return total


@cache
def setup(row):
    w, h, al, la, U, D2 = row
    alpha, l, u, v = (Q(i, 1000) for i in (al, la, U, D2))
    b = H, V, w - 2
    V5 = vol(*b)

    def rho(x):
        return polar(x, b, b, b, b) / V5

    a = rho((1, 0, 0))
    g = rho((1, 1, 0)) - a
    c = rho((1, 1, 1)) - a - g
    assert a * H + g * V + c * (w - 2) == 1 and min(a, g, c) > 0
    z = rho((h + 5, large[1] + 4, large[2] + 6))
    p0 = c + (a + g) / 3
    assert H > V > w + 1 and w > 10
    beta = (Q(35, 12) + Q(3, 4 * (w - 2))) * (K + 4) ** 3 * V5 / (alpha * B)
    T = 4 * K**3 * V5 / (alpha * B)
    R = max(Q(n, d) for n, d in zip((92000, *short[1:3]), b))

    def pad(y):
        return y + 2 * (a + g) * y / (3 * p0) + 3 * (a + g + c)

    def non(y):
        return alpha * T * Q(w, w - 2) * pad(y) ** 4

    def clip(y):
        return alpha * l * y - non(y)

    assert 0 < a + g < u < v and 0 < alpha < 1
    for y in (a + g, u):
        assert clip(y) > R * alpha * T * pad(y) ** 4
        assert clip(y) > y / (45 * p0)
    for y in (u, v):
        assert l * l * y - l >= T * pad(y) ** 5 / y
    assert (l * l - beta) * v >= l > 0
    return a, g, c, u, clip, non, alpha, l, beta, V5, z


def lowclip(row, e, d, h):
    a, g, c, u, clip, *_ = setup(row)
    lo = (a + g) * d + c * e
    hi = min(u, a * h + g * d + c * e)
    return min(clip(lo), clip(hi)) if lo <= hi else None


def cost(e, d):
    c = max(e, 10 if e >= 9 else 5)
    h = 2026
    b = max(d, c + 2)
    y = (h, b, c)
    E = (h - 1, b - 1, c - 2)
    O = (h - 1, b - 1, c - 3)
    G = (h, b, c + 1)

    def mix(*v):
        return polar((3100000, *large[1:3]), y, *v)

    assert all(5 * x >= z for x, z in zip(E, G)) and (K + 4) * (h - 1) > N - A
    z = mix(E, E, E)
    if e >= 6:
        z += mix(O, E, E)
    if e >= 9:
        I = (h - 2, b - 2, c - 6)
        J = (h - 3, b - 3, c - 9)
        z += mix(O, I, E) / 2 + mix(O, I, G) / 4 + mix(O, I, J) / 6
    return Q(ceil(z * (K + 4) ** 3), B)


def force():
    worst = (0,)
    n = 0
    for e, dmax in enumerate(firsts, 3):
        for d in range((e + 2) // 3, dmax + 1):
            bill = cost(e, d)
            for row in rows:
                q = lowclip(row, e, d, 2026)
                if q is not None:
                    n += 1
                    worst = max(worst, (bill / q, e, d, row[0]))
    assert worst[0] < 1
    print("force", n, ceil(worst[0] * 10**6), worst[1:])


def price(e, d):
    return Q(435 * e + 17 * d, 10000)


def polar_test():
    assert B == 154095187621958656428822154526901524485 and 7 * H < K and N - A + 1 < K
    assert dim(primary, H - 1)[1] <= 0 < dim(primary, H)[1]
    print("primary", dim(primary, H), dim(primary, H - 1)[1])
    print("top", [p[0] * A - D * p[1] for p in mom])
    assert lower(0) < B
    prev = 2
    for row in rows:
        w, h = row[:2]
        _a, _g, _c, _u, _clip, _non, alpha, l, beta, V5, z = setup(row)
        t, E = fee(h)
        pay = max(lower(s) + E + ceil(alpha * B) for s in range(prev + 1, w + 1))
        pop, net = dim(large, h)
        total = rank(pop, V5, z, l, beta)
        print("row", prev + 1, w, t, ceil(Q(pay * 10**6, B)), total, net - gap * total)
        assert pay < B and net > gap * total
        prev = w
    assert prev == W


def deletion():
    prev = 2
    for row in rows:
        w, h = row[:2]
        a, g, c, _u, _clip, non, alpha, l, beta, V5, z = setup(row)
        _t, E = fee(h)
        pop, net = dim(large, h)
        worst = None
        for r in range(3, 13):
            if r > w:
                continue
            Dmax = final[r - 3]
            rmin = (r + 2) // 3
            if prev < r:
                # F=C. Bound individual height and degree by the aggregate caps.
                extra = max(
                    non(a * heights[r - 3] + g * Dmax + c * e) / e
                    for e in range(3, r + 1)
                )
                T = Q(lower(r) + E, B) + price(r, Dmax) + r * extra
                print("equal", r, ceil(T * 10**6))
                assert T < 1
            raw = min(
                Q(B - lower(s) - E, B) for s in range(max(prev + 1, r + 3), w + 1)
            )
            pairs = [
                (e, d, val)
                for e in range(3, r + 1)
                for d in range((e + 2) // 3, Dmax + 1)
                if (val := lowclip(row, e, d, heights[e - 3])) is not None
            ]
            # lower bound on tau+sum(clip), upper on tau
            mn = min(q / e for e, d, q in pairs)
            diff = min((q - price(e, d)) / e for e, d, q in pairs)
            s = min(alpha + r * mn, raw + r * diff)
            tau = min(alpha, raw - price(r, rmin))
            assert 0 < raw - price(r, Dmax) and s > 0
            debit = (a + g) * rmin + c * r
            lam = l * alpha / s
            assert tau > 0
            caps = None
            if w == 46:
                caps = list(islice(levels(h, rmin, rmin, r), ceil(lam * z) - 1))
            total = rank(pop, V5, z, lam, beta * tau * alpha / s**2, debit, caps)
            margin = net - gap * total
            assert margin > 0, (row, r, margin)
            if worst is None or margin < worst[0]:
                worst = margin, r
        print("deletion", w, *worst)
        prev = w


def ordinary(h, a, d, w):
    pop, net = dim(short, h)
    ranks = 0
    for i in range(1, 1 + min(h // a, 1356 // d, 574 // w, 157)):
        # counts the same cubes as the 690 verifier
        x = h - a * i + 5
        y = min(x, 1360 - d * i)
        z = min(580 - w * i, 3 * y)
        ranks += min(pop, int(vol(max(x, z), max(y, z), z) / 120))
    return net - gap * ranks


def levels(h, a, d, w):
    pop, _net = dim(large, h)
    m, v, b, l, u, j, c, f = large
    for i in range(1, 1 + min(h // a, v // d, b // w, l)):
        H = h - a * i
        D0 = min(H, v - i * d, (m * A - (i - 1) * gap - 1) // D - i * d)
        W = b - w * i
        L = l - i
        U = u - 2 * i
        J = j - i
        C = c - 3 * i
        F = f - i * max(d, 2 * ((w + 2) // 3))
        if min(H, D0, W, L, U, J, C, F) < 0:
            break
        level = 0
        # Fix x. For each ell, j is an integer from 0 to the smallest of
        # y-ell, floor((C-3ell)/2) and z-2ell. Sum the three intervals.
        for x in range(1 + min(D0, W, F // 2)):
            y = min(x, J)
            z = min(W - x, U)
            size = min(L, y, z // 2, C // 3) + 1
            left = max(0, min(size, z - y + 1, C - 2 * y + 1))
            right = min(size, max(left, 2 * z - C))
            b0 = right - left
            count = left * (2 * y + 3 - left) // 2 + (size - right) * (
                z + 2 - size - right
            )
            odd = (b0 + ((C - left) % 2)) // 2
            count += (b0 * (C + 2) - 3 * (right + left - 1) * b0 // 2 - odd) // 2
            tmax = min(D0, F - x)
            level += count * ((1 + tmax - x) * (2 * H + 2 - x - tmax) // 2)
        assert 0 <= level <= pop
        assert level == quotient(H, D0, W, L, U, J, C, F)
        yield level


def linear(h, a, d, w):
    pop, net = dim(large, h)
    m = large[0]
    rank = sum(levels(h, a, d, w))
    margin = net - gap * rank
    assert margin > 0, (w, d, h, margin)
    return margin, (m * pop * A - net - D * rank) // (m * pop - rank) + 1


def compress():
    assert all(all(a >= b for a, b in pairwise(xs)) for xs in (firsts, heights, final))
    u = [ordinary(24000, 2027, 1, 3), ordinary(92000, 6, 6, 16)]
    u.extend(ordinary(92000, d + 1, d + 1, e) for e, d in enumerate(firsts, 3))
    assert min(u) > 0
    print("short", len(u), min(u), u[:2], flush=True)
    print("next", linear(3100000, 5, 5, 13), flush=True)
    for w, (a, d) in enumerate(zip(heights, final), 3):
        print(
            w,
            linear(163000, a + 1, (w + 2) // 3, w),
            linear(3100000, d + 1, d + 1, w),
            flush=True,
        )


if __name__ == "__main__":
    for shape in (primary, short, large):
        assert mom[shape] == moments(shape)
        print("moments", shape[0], mom[shape])
    polar_test()
    force()
    compress()
    deletion()
    print("PASS. Conditional polar reduction only.")
