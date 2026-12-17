"""Exact polar and common-power replay for 727,690,000 marks.

Run python3.12 -I -S -B probe_mca_polar_compression.py [--audit] [--slow] [--loads].
No input files. All arithmetic is integral or rational. The geometry and
the terminal upper bound on regular labels are separate obligations.

Adapted from probe_mca_clipped_rank.py and probe_mca_polar_orders.py,
using distinct systems for the first cut and the moving rank estimate.
"""

import itertools
from argparse import ArgumentParser
from array import array
from fractions import Fraction as Q
from functools import cache
from math import ceil, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N = 2**30
K = N // 2
D = K - 1
A = 727_690_000
GAP = A - D
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
THETA = Q(N * K, A)
C1 = 2 * THETA + 1
C2 = 3 * THETA**2 + C1
H = 10673
# Order, t, index, ell, j+2ell, j+ell, 2j+3ell, t+2ceil(x/2).
PRIMARY = (171, 231, 100, 28, 56, 45, 92, 291)
SHORT = (1000, 1356, 574, 157, 315, 259, 528, 1704)
RANK = (3200, 4323, 1914, 554, 1110, 870, 1782, 5469)
# Upper index of F, rank height, then alpha, lambda, u, v in thousandths.
ROWS = (
    (45, 321000, 521, 3590, 291, 765),
    (57, 276000, 800, 3700, 286, 760),
    (75, 235000, 885, 5100, 250, 744),
    (88, 214000, 950, 5400, 225, 728),
    (98, 204000, 986, 5750, 210, 715),
    (100, 200000, 998, 5550, 207, 711),
)
FIRST = (57, 55, 52, 49, 46, 43, 40, 37, 33, 29, 23, 16, 8)
MIDDLE = (44, 41, 39, 36, 33, 30, 26, 22, 16, 9)
FINAL = (37, 36, 34, 32, 30, 27, 24, 19, 13, 5)
HEIGHT = (1393, 1357, 1327, 1295, 1254, 1218, 1180, 1131, 1088, 1042)


def gain_events(shape):
    """Difference events for intervals in y=x+q, swept by key r+q.

    For each (j,ell) and gain threshold r, increment [left,stop). Split
    the maximum defining q into three affine ceilings. On each residue
    modulo b the key advances by b+1 and left advances by one. The stop
    is constant until r exceeds width, then decreases by b. Encode each
    such progression by two events. An event at -y-1 removes a run at y.
    """
    m, _, w, last, double, pair, high, _ = shape
    # Each entry is (key stride, y stride, sign) with sparse event rows.
    events = {
        (b + 1, dy, sign): [array("i") for _ in range(m + 1)]
        for b in (1, 2, 3)
        for dy, sign in ((1, 1), (0, -1), (-b, -1))
    }
    diff = [0] * (w + 2)
    for ell in range(last + 1):
        f = last - ell
        top = min(
            (w - 3 * ell) // 2, double - 2 * ell, pair - ell, (high - 3 * ell) // 2
        )
        for j in range(top + 1):
            start = j + ell
            width = w - 2 * j - 3 * ell
            end = start + width + 1
            diff[start] += 1
            diff[end] -= 1
            a, d, c = double - j - 2 * ell, pair - start, high - 2 * j - 3 * ell
            u = min(
                2 * a,
                a + f,
                j + a,
                2 * d,
                d + f,
                2 * (c // 2),
                c // 2 + f,
                2 * (c + j) // 3,
                (c + j + f) // 2,
            )
            # Max gain at i=0. Equivalent to r<=width+min(j,f),
            # q<=width and q+r<=2*width for the least admissible q.
            top_r = min(
                width + min(j, f),
                3 * width // 2,
                (4 * width + f) // 3,
                width + u,
                (2 * width + u) // 2,
            )
            # q=ceil(max(r/3,(r-f)/2,r-u)). The middle piece may vanish.
            cut = min(3 * f, 3 * u // 2, top_r)
            lo = 1
            for b, offset, hi in (
                (3, 0, cut),
                (2, f, min(2 * u - f, top_r)),
                (1, u, top_r),
            ):
                if hi < lo:
                    continue
                step = b + 1
                left = events[step, 1, 1]
                for r in range(lo, min(lo + b, hi + 1)):
                    q = (r - offset + b - 1) // b
                    key = r + q
                    if key > m:
                        continue
                    size = min((hi - r) // b, (m - key) // step) + 1
                    after = key + step * size
                    left[key].append(start + q)
                    if after <= m:
                        left[after].append(~(start + q + size))
                    flat = min(size, max(0, (width - r) // b + 1))
                    switch = key + step * flat
                    if flat:
                        right = events[step, 0, -1]
                        right[key].append(end)
                        if switch <= m:
                            right[switch].append(~end)
                    if flat < size:
                        right = events[step, -b, -1]
                        stop = end + width - r - b * flat
                        right[switch].append(stop)
                        if after <= m:
                            right[after].append(~(stop - b * (size - flat)))
                lo = hi + 1
    return diff, events


@cache
def moments(shape):
    """Sum 1,t,loss,t²,t*loss before scalar multiplicity."""
    m, v, w, *_, cap = shape
    diff, events = gain_events(shape)
    limits = [min(v - x, cap - 2 * x - x % 2) for x in range(w + 1)]
    assert min(limits) >= 0
    count = first = loss = second = weighted = triples = 0
    for x, limit in enumerate(limits):
        triples += diff[x]
        n = limit + 1
        r = min(n, m)
        base = m * r - r * (r - 1) // 2
        count += triples * n
        first += triples * n * (2 * x + n - 1) // 2
        second += triples * (n * x * (x + n - 1) + n * (n - 1) * (2 * n - 1) // 6)
        loss += triples * base
        weighted += triples * (
            x * base + m * r * (r - 1) // 2 - r * (r - 1) * (2 * r - 1) // 6
        )
    assert triples + diff[-1] == 0

    # Store only nonzero progression counts on each line y-floor(key/step)*dy.
    # At fixed key the y-interval contributions sum by a single prefix.
    lines = [
        (step, dy, sign, rows, [{} for _ in range(step)])
        for (step, dy, sign), rows in events.items()
    ]
    for key in range(1, m + 1):
        delta = [0] * (w + 2)
        for step, dy, sign, rows, active in lines:
            shift = key // step * dy
            live = active[key % step]
            for p in rows[key]:
                if p >= 0:
                    i = p - shift
                    live[i] = live.get(i, 0) + 1
                else:
                    i = ~p - shift
                    live[i] -= 1
                    if not live[i]:
                        del live[i]
            for i, num in live.items():
                assert 0 <= i + shift <= w + 1 and num > 0
                delta[i + shift] += sign * num
        # t ranges from y to y+min(limit,m-key).
        slack = m - key
        mult = 0
        for y, limit in enumerate(limits):
            mult += delta[y]
            if mult:
                assert mult > 0
                n = (min(slack, limit)) + 1
                loss -= mult * n
                weighted -= mult * n * (2 * y + n - 1) // 2
        assert mult + delta[-1] == 0
    return count, first, loss, second, weighted


def reference_moments(shape):
    """Slow audit using every gain threshold, without progression events.

    Pack one prefix of t sums and counts in an unsigned 64-bit word.
    Totals outside the prefix table use unrestricted Python integers.
    """
    m, v, w, last, double, pair, high, cap = shape
    limits = [min(v - y, cap - 2 * y - y % 2) for y in range(w + 1)]
    unit = 1 << 24
    assert (w + 1) * (m + 1) < unit and unit * v + 1 < 2**40
    table = []
    for slack in range(m + 1):
        row = array("Q", [0])
        total = 0
        for y, limit in enumerate(limits):
            size = min(limit, slack) + 1
            total += unit * (size * (2 * y + size - 1) // 2) + size
            row.append(total)
        table.append(row)
    counts = [0] * (w + 2)
    gain = gain_t = 0
    for j in range(pair + 1):
        for ell in range(last + 1):
            width = w - 2 * j - 3 * ell
            f, a, b, c = (
                last - ell,
                double - j - 2 * ell,
                pair - j - ell,
                high - 2 * j - 3 * ell,
            )
            if min(width, a, b, c) < 0:
                break
            u = min(
                2 * a,
                a + f,
                j + a,
                2 * b,
                b + f,
                c - c % 2,
                c // 2 + f,
                (2 * c + 2 * j) // 3,
                (c + j + f) // 2,
            )
            start = j + ell
            counts[start] += 1
            counts[start + width + 1] -= 1
            for r in range(1, width + min(j, f) + 1):
                q = max((r + 2) // 3, (r - f + 1) // 2, r - u)
                left = start + q
                stop = start + 1 + min(width, 2 * width - r)
                if left >= stop or m < r + q:
                    break
                prefix = table[m - r - q]
                t_sum, n = divmod(prefix[stop] - prefix[left], unit)
                gain += n
                gain_t += t_sum
    n = j = j2 = triples = 0
    loss, weighted = -gain, -gain_t
    for x in range(w + 1):
        triples += counts[x]
        for t in range(x, min(v, cap - 2 * ((x + 1) // 2)) + 1):
            rank = triples * max(0, m - t + x)
            n += triples
            j += triples * t
            j2 += triples * t * t
            loss += rank
            weighted += rank * t
    return n, j, loss, j2, weighted


@cache
def budget(shape, h):
    """Signed lengths are valid lower bounds even for the short shape."""
    m, v, *_ = shape
    assert h >= v and m * A < P
    n, j, loss, j2, weighted = moments(shape)
    pop = (h + 1) * n - j
    net = m * A * pop - D * ((h + 1) * j - j2) - N * ((h + 1) * loss - weighted)
    return pop, net


def poly(h, d, w):
    """216 times the polynomial extending the ordinary five-volume."""
    return w**3 * (360 * d * (2 * h - d) - 330 * h * w + 85 * w * w)


def volume(h, d, w):
    assert h >= d >= w >= 0
    return Q(poly(h, d, w), 216)


@cache
def gradient(h, d, w):
    """Mixed row [base^4,-]. Check by interpolating the degree-five polynomial."""
    v = volume(h, d, w)
    nums = (
        (720 * d - 330 * w) * w**3,
        720 * (h - d) * w**3,
        w * w * (1080 * d * (2 * h - d) - 1320 * h * w + 425 * w * w),
    )
    row = tuple(Q(x, 1080) for x in nums)
    base = h, d, w
    assert sum(x * y for x, y in zip(base, row)) == v and min(row) >= 0
    for i, value in enumerate(row):
        derivative = sum(
            weight * poly(*(x + t * (j == i) for j, x in enumerate(base)))
            for t, weight in enumerate((-137, 300, -300, 200, -75, 12))
        )
        assert derivative == 60 * 216 * 5 * value
    return row


@cache
def lower(s):
    h, d, w = H, PRIMARY[1], PRIMARY[2] - s + 2
    assert 0 <= s <= PRIMARY[2] and h >= d >= w > 0
    v4 = 3 * w * w * (h * (2 * d - w) - d * d) + Q(7 * w**4, 8)
    cost = 4 * K**3
    return ceil(1000 * H + (cost + 2 * C2) * v4 + 6 * C2 * h * d * w + 2 * C1 * h * d)


@cache
def discard(h):
    z = H, PRIMARY[1], PRIMARY[2] + 2
    target = h + H, RANK[1] + PRIMARY[1], RANK[2] + z[2]
    assert z[2] % 6 == 0 and target == (h + H, 4554, 2016)
    mult = max((t + x - 1) // x for t, x in zip(target, z))
    assert H * (h + H) < P and h >= H
    return mult, ceil(100 * h + 4 * C2 * mult**2 * volume(*z))


@cache
def parameters(row):
    w, h, *data = row
    alpha, lam, u, v = (Q(i, 1000) for i in data)
    base = H, PRIMARY[1], w
    vol = volume(*base)
    a, b, c = (d / vol for d in gradient(*base))
    assert min(a, b, c) > 0 and 0 < alpha < 1
    z = a * (h + 5) + b * (RANK[1] + 4) + c * (RANK[2] + 6)
    p0 = c + (a + b) / 3
    beta = (Q(35, 12) + Q(1, 4 * w)) * (K + 4) ** 3 * vol / (alpha * B)
    small = 4 * K**3 * vol / (alpha * B)
    ratio = max(Q(x, y) for x, y in zip((92000, *SHORT[1:3]), base))

    def pad(y):
        return y + 2 * (a + b) * y / (3 * p0) + 3 * (a + b + c)

    def clip(y):
        return alpha * (lam * y - small * pad(y) ** 4)

    assert 0 < a + b < u < v and lam > 0
    assert 45 <= w <= PRIMARY[2] and H > PRIMARY[1] > w + 1
    for y in (a + b, u):
        assert clip(y) >= y / (45 * p0)
        assert clip(y) > ratio * alpha * small * pad(y) ** 4
    for y in (u, v):
        assert lam**2 * y - lam >= small * pad(y) ** 5 / y
    assert lam**2 > beta > 0 and (lam**2 - beta) * v >= lam
    return vol, z, alpha, lam, beta, a, b, c, u, clip


def rank_sum(pop, vol, z, lam, beta, bisect=False):
    """Outward bounds for the maximizer from the smaller quadratic root."""
    assert lam > 0 and lam**2 > beta > 0
    if bisect:
        lo, hi = Q(0), lam
        for _ in range(100):
            mid = (lo + hi) / 2
            if 3 * mid**2 + 5 * beta > 8 * lam * mid:
                lo = mid
            else:
                hi = mid
    else:
        scale = 1 << 55
        root = isqrt(int((16 * lam**2 - 15 * beta) * scale**2))
        lo = (4 * lam - Q(root + 1, scale)) / 3
        hi = (4 * lam - Q(root, scale)) / 3
    assert 0 < lo < hi < lam and hi**2 < beta
    assert (
        3 * lo**2 - 8 * lam * lo + 5 * beta >= 0 >= 3 * hi**2 - 8 * lam * hi + 5 * beta
    )
    total = 0
    top = ceil(lam * z) - 1
    for level in range(1, top + 1):
        x = min(z, (lam * z - level) / (lam - hi))
        q = min(lo, Q(level, z))
        bound = min(pop, int(vol * x**5 * (1 - q * q / beta) ** 4 / 120))
        total += bound
    return total


def boxes(pop, vol, z, lam, beta):
    """Independent upper bound by 4000 intervals for x/z, without a root."""
    bins, scale = 4000, 10**8
    ll = int(lam * scale)
    den = beta.numerator * scale**2
    factor = vol * z**5 / (120 * bins**5 * den**4)
    powers = [i**5 for i in range(1, bins + 1)]
    total = 0
    for level in range(1, ceil(lam * z)):
        shift = (lam - level / z) * bins * scale
        num, div = shift.numerator, shift.denominator
        best = 0
        for i, power in enumerate(powers):
            q = max(0, ll + (-num) // (div * i)) if i else 0
            rem = den - beta.denominator * q * q
            if rem <= 0:
                break
            best = max(best, power * rem**4)
        total += min(pop, int(factor * best))
    return total


def branches():
    start = 3
    for row in ROWS:
        assert start <= row[0] <= PRIMARY[2]
        yield row, range(start, row[0] + 1)
        start = row[0] + 1
    assert start == PRIMARY[2] + 1


def ppm(value):
    return ceil(value * 10**6)


def polar(audit):
    assert lower(0) < B
    assert 7 * H < K and N - A + 1 <= K and PRIMARY[0] * A > D * PRIMARY[1]
    print("empty F ppm", ppm(Q(lower(0), B)))
    for row, indices in branches():
        w, h = row[:2]
        vol, z, alpha, lam, beta, *_ = parameters(row)
        mult, fee = discard(h)
        paid = max(lower(s) + fee + ceil(alpha * B) for s in indices)
        pop, net = budget(RANK, h)
        total = rank_sum(pop, vol, z, lam, beta)
        assert paid < B and net > GAP * total
        print(
            "polar",
            indices.start,
            w,
            "T0",
            mult,
            "ppm",
            ppm(Q(paid, B)),
            "sum",
            total,
            "surplus",
            net - GAP * total,
        )
        if audit:
            upper = boxes(pop, vol, z, lam, beta)
            tight = rank_sum(pop, vol, z, lam, beta, bisect=True)
            assert upper >= total >= tight and net > GAP * upper
            print("  bisection", tight, "surplus", net - GAP * tight)
            print("  boxes", upper, "surplus", net - GAP * upper)


@cache
def minimum(row, w, d, height):
    """Minimum clip on a continuous height interval, including the u limit."""
    *_, a, b, c, u, clip = parameters(row)
    lo = (a + b) * d + c * w
    hi = min(u, a * height + b * d + c * w)
    if lo <= hi:
        return min(clip(lo), clip(hi))
    return None


def force(degrees, height, h):
    """Test individual missed-factor costs against *unaugmented* clips."""
    worst = (0,)
    cases = 0
    for w, top in enumerate(degrees, 3):
        for d in range((w + 2) // 3, top + 1):
            e = w + 3
            mixed = gradient(max(e, height), max(e, d), e)
            cost = 4 * K**3 * sum(x * y for x, y in zip(mixed, (h, *RANK[1:3]))) / B
            for row in ROWS:
                raw = minimum(row, w, d, height)
                if raw is not None:
                    assert cost < raw
                    cases += 1
                    worst = max(worst, (cost / raw, w, d, row[0]))
    assert cases
    print(
        "force through", h, "cases", cases, "ppm", ppm(worst[0]), "w,d,row", worst[1:]
    )


def quotient(h, v, w, last, double, pair, high, cap, alternate=False):
    """Exact linear quotient population by second differences in x."""
    if min(h, v, w, last, double, pair, high, cap) < 0:
        return 0
    diff = [0] * (w + 3)
    if not alternate:
        # At fixed ell, j=0..top contributes x=ell+j..w-2ell-j.
        for ell in range(min(last, w // 3) + 1):
            top = min(
                (w - 3 * ell) // 2, double - 2 * ell, pair - ell, (high - 3 * ell) // 2
            )
            if top < 0:
                break
            diff[ell] += 1
            diff[ell + top + 1] -= 1
            diff[w - 2 * ell - top + 1] -= 1
            diff[w - 2 * ell + 2] += 1
    else:
        # At fixed p=j+ell, ell=0..b contributes x=p..w-p-ell.
        for p in range(min(pair, w // 2, high // 2, double) + 1):
            b = min(last, p, double - p, high - 2 * p, w - 2 * p)
            diff[p] += b + 1
            diff[p + 1] -= b + 1
            diff[w - p - b + 1] -= 1
            diff[w - p + 2] += 1
    count = slope = total = 0
    for x in range(min(w, v, h, cap // 2) + 1):
        slope += diff[x]
        count += slope
        end = min(v, h, cap - x)
        total += count * (end - x + 1) * (2 * h + 2 - x - end) // 2
    return total


def levels(shape, h, height, degree, index, linear, audit):
    m, v, w, last, double, pair, high, cap = shape
    pop, _ = budget(shape, h)
    for level in range(1, 1 + min(h // height, v // degree, w // index, last)):
        a, d, e = h - level * height, v - level * degree, w - level * index
        if not linear:
            x = a + 5
            y = min(x, d + 4)
            z = min(3 * y, e + 6)
            yield min(pop, int(volume(max(x, z), max(y, z), z) / 120))
            continue
        cutoff = (m * A - (level - 1) * GAP - 1) // D
        caps = (
            a,
            min(a, d, cutoff - level * degree),
            e,
            last - level,
            double - 2 * level,
            pair - level,
            high - 3 * level,
            cap - level * max(degree, 2 * ((index + 2) // 3)),
        )
        count = quotient(*caps)
        if audit:
            assert count == quotient(*caps, alternate=True)
        yield count


def corner(shape, h, height, degree, index, linear=False, audit=False):
    _, net = budget(shape, h)
    ranks = levels(shape, h, height, degree, index, linear, audit)
    margin = net - GAP * sum(ranks)
    assert margin > 0, (shape, h, height, degree, index, margin)
    return margin


def ordinary(shape, h, degrees):
    # Exclude the next index, then one degree above each table entry.
    w = len(degrees) + 3
    d = (w + 2) // 3
    margins = [corner(shape, h, d, d, w)]
    margins.extend(corner(shape, h, d + 1, d + 1, i) for i, d in enumerate(degrees, 3))
    print("ordinary", h, "index <=", w - 1, "degrees", degrees, "min", min(margins))


def compression(audit):
    assert SHORT[1] <= 24000 and RANK[1] <= 68000
    for bounds in (FIRST, MIDDLE, FINAL, HEIGHT):
        assert all(x >= y for x, y in itertools.pairwise(bounds))
    assert len(FIRST) == 13 and len(FINAL) == len(HEIGHT) == len(MIDDLE) == 10
    ordinary(SHORT, 92000, FIRST)
    print("height <= 1949 surplus", corner(SHORT, 24000, 1950, 1, 3))
    force(FIRST, 1949, 68000)
    print("height <= 1442 surplus", corner(RANK, 68000, 1443, 1, 3))
    force(FIRST, 1442, 800000)
    ordinary(RANK, 800000, MIDDLE)
    force(MIDDLE, 1442, 1500000)
    margins = []
    for w, (d, a) in enumerate(zip(FINAL, HEIGHT, strict=True), 3):
        left = corner(RANK, 68000, a + 1, (w + 2) // 3, w, True, audit)
        right = corner(RANK, 1500000, d + 1, d + 1, w, True, audit)
        print("linear", w, "degree", d, "height", a, "surpluses H,d", left, right)
        margins.extend((left, right))
    print("minimum linear surplus", min(margins))


def loads(verbose):
    """Check every feasible (row,s,w,d) and both clipped height endpoints."""
    results = {}
    cases = 0
    for row, indices in branches():
        _, _, alpha, *_ = parameters(row)
        _, fee = discard(row[1])
        reserve = {
            s: Q(B - lower(s) - fee - ceil(B * alpha), B * min(s, 12)) for s in indices
        }
        assert min(reserve.values()) > 0
        for w, (d0, h0) in enumerate(zip(FINAL, HEIGHT, strict=True), 3):
            for d in range((w + 2) // 3, d0 + 1):
                raw = minimum(row, w, d, h0)
                if raw is None:
                    continue
                for s, spare in reserve.items():
                    if s < w:
                        continue
                    value = raw + w * spare
                    assert 31 * value > w
                    cases += 1
                    key = w, d
                    results[key] = min(results.get(key, (1,)), (value, row[0], s))
    assert len(results) == 239 and cases == 22649
    if verbose:
        print("# w d floor_ppm floor_ppm_per_index row s")
        for (w, d), (x, limit, s) in sorted(results.items()):
            print(w, d, int(x * 10**6), int(x * 10**6 / w), limit, s)
    best, *where = min(
        (x / w, w, d, limit, s) for (w, d), (x, limit, s) in results.items()
    )
    print(
        "wB/31 passed",
        cases,
        "cases",
        len(results),
        "pairs",
        "minimum per index (floor, 10^-15)",
        int(best * 10**15),
        "w,d,row,s",
        where,
    )
    print("minimum per index exact", best)
    partition = min(
        (
            Q(B - lower(s) - discard(row[1])[1] - ceil(B * parameters(row)[2]), B)
            + credit(row, r)
        )
        / r
        for row, indices in branches()
        for s in indices
        for r in range(3, min(s, 12) + 1)
    )
    raw = minimum(ROWS[0], 12, 4, HEIGHT[-1]) / 12
    assert partition == best and raw < Q(1, 35) < Q(1, 31) < best
    print(
        "partition minimum matched, raw example per index (floor, 10^-15)",
        int(raw * 10**15),
    )


@cache
def credit(row, r):
    """Min-plus convolution over all partitions of r with parts at least 3."""
    if r == 0:
        return Q(0)
    return min(
        min(
            x
            for d in range((w + 2) // 3, FINAL[w - 3] + 1)
            if (x := minimum(row, w, d, HEIGHT[w - 3])) is not None
        )
        + credit(row, r - w)
        for w in range(3, r + 1)
        if r - w not in (1, 2)
    )


def small_checks():
    """Exercise the rounded pivot formula directly, without gain inversion."""
    from random import Random

    rng = Random(727690000)
    for _ in range(96):
        w = rng.randrange(2, 19)
        v, m = rng.randint(w, 2 * w), rng.randint(1, 2 * w)
        cap = 2 * w + w % 2 + rng.randrange(w)
        last, double, pair, high = (rng.randint(0, w) for _ in range(4))
        shape = m, v, w, last, double, pair, high, cap
        n = first = loss = second = weighted = 0
        for ell in range(last + 1):
            for j in range(w // 2 + 1):
                f, a, b, c = (
                    last - ell,
                    double - j - 2 * ell,
                    pair - j - ell,
                    high - 2 * j - 3 * ell,
                )
                if min(a, b, c) < 0:
                    continue
                u = min(
                    2 * a,
                    a + f,
                    j + a,
                    2 * b,
                    b + f,
                    c - c % 2,
                    c // 2 + f,
                    2 * (c + j) // 3,
                    (c + j + f) // 2,
                )
                for i in range(w - 2 * j - 3 * ell + 1):
                    x = i + j + ell
                    e = w - i - 2 * j - 3 * ell
                    for t in range(x, v + 1):
                        s = t - x
                        p = min(s, e, 2 * ((cap - t) // 2) - x)
                        if p < 0:
                            continue
                        g = min(
                            3 * p,
                            2 * p + f,
                            (6 * e + 3 * i) // 4,
                            (4 * e + 2 * i + f) // 3,
                            e + i + f,
                            e + i + j,
                            p + u,
                            (2 * e + i + u) // 2,
                        )
                        value = max(0, m - s - g)
                        n += 1
                        first += t
                        loss += value
                        second += t * t
                        weighted += t * value
        assert (
            moments(shape)
            == reference_moments(shape)
            == (n, first, loss, second, weighted)
        )
        h = rng.randrange(2 * w + 1)
        cut = rng.randrange(3 * w + 1)
        caps = h, v, w, last, double, pair, high, cut
        direct = sum(
            h + 1 - t
            for ell in range(last + 1)
            for j in range(pair - ell + 1)
            if j + 2 * ell <= double and 2 * j + 3 * ell <= high
            for x in range(j + ell, w - j - 2 * ell + 1)
            for t in range(x, min(v, h, cut - x) + 1)
        )
        assert direct == quotient(*caps) == quotient(*caps, alternate=True)
    print("96 small moment and quotient enumerations matched")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--loads", action="store_true", help="print the 239 load rows")
    parser.add_argument(
        "--audit",
        action="store_true",
        help="also check rank boxes, bisection and alternate quotient counts",
    )
    parser.add_argument(
        "--slow",
        action="store_true",
        help="also recompute all moments one gain threshold at a time",
    )
    args = parser.parse_args()
    print("marks", A, "gap", GAP, "B", B)
    for shape in (PRIMARY, SHORT, RANK):
        values = moments(shape)
        print(
            "shape",
            shape,
            "moments",
            values,
            "top",
            shape[0] * A - shape[1] * D,
            flush=True,
        )
        if args.slow:
            assert reference_moments(shape) == values
            print("  direct threshold sum matched", flush=True)
    pop, net = budget(PRIMARY, H)
    prev = budget(PRIMARY, H - 1)[1]
    assert prev <= 0 < net
    print("primary population", pop, "net", net, "previous", prev)
    if args.audit:
        small_checks()
    polar(args.audit)
    compression(args.audit)
    loads(args.loads)
    print(
        "PASS conditional arithmetic. Terminal regular loads and MCA safety remain separate."
    )


if __name__ == "__main__":
    main()
