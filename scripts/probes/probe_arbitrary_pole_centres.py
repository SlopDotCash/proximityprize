"""Arithmetic for arbitrary-pole-centres.md. Uses the BLS exclusions in quotient-escape.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_arbitrary_pole_centres.py")

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt

from fpylll import FPLLL

if __package__:
    from .fourth_order_lists import quotient_escape as qe
else:
    from fourth_order_lists import quotient_escape as qe

palette = qe.pole_palette
lattice = qe.lattice
W = palette.W
P = palette.BLS
B = P >> 128
H = 2**22
SIZES = (129, 130, 131)
TAU = 1897217860294651519686881360923731712
MASKS = 159868837758
U = 107 * 10**29
U5 = 3 * 10**30
HEAVY = 32768
J = (H + 131) // 132


def rank(rows):
    """A lower bound on rational rank by reduction modulo 101."""
    basis = {}
    for row in rows:
        while True:
            pivot = next((i for i, x in enumerate(row) if x % 101), None)
            if pivot is None:
                break
            value = row[pivot]
            if pivot not in basis:
                basis[pivot] = [(x * pow(value, -1, 101)) % 101 for x in row]
                break
            row = [
                (x - value * y) % 101 for x, y in zip(row, basis[pivot], strict=True)
            ]
    return len(basis)


def level(a):
    return (a & -a).bit_length() - 1


def contrast(v, j):
    size = 64 >> j
    return [v[k] - v[size - 1 - k] for k in range(size // 2)]


def ranks():
    matrix = lattice.exponent_rows(256)
    frequencies = []
    for q in range(7):
        r = 1 << q
        cols = {
            a: [row[(r - a) % 256] - row[(r + a) % 256] for row in matrix]
            for a in range(1, 128)
        }
        for j in range(q):
            reps = [a for a in range(1, 64) if level(a) == j]
            assert rank([contrast(cols[a], j) for a in reps]) == len(reps)
            assert all(contrast(cols[a], j) == contrast(cols[128 - a], j) for a in reps)
            assert all(not any(contrast(cols[a], j)) for a in cols if level(a) > j)
        if q == 6:
            continue
        reps = [a for a in range(1, 65) if level(a) > q]
        assert rank([contrast(cols[a], q) for a in reps]) == len(reps)
        assert all(contrast(cols[a], q) == contrast(cols[128 - a], q) for a in reps)
        assert all(not any(contrast(cols[a], q)) for a in cols if level(a) == q)
        block = [a for a in range(1, 64) if level(a) == q and a != r]
        if q == 0:
            assert rank([cols[a] for a in block]) == len(block)
            continue
        # Project the actual order-256 columns, avoiding any relabelling convention.
        choices = [(cols[a][: 32 >> q], cols[128 - a][: 32 >> q]) for a in block]
        freq = Counter(len(block) - rank(rows) for rows in product(*choices))
        assert sum(freq.values()) == 2 ** len(block) and max(freq) <= 2
        print("shift order and deficiencies", 256 >> q, freq, flush=True)
        frequencies.append(freq)
    return frequencies


def orientations():
    """Pack m in base 2^160. The root singleton is charged at the end."""
    assert qe.masks() * 2**63 < 2**160
    states = Counter({(i, i, i): 1 for i in range(3)})
    for _ in range(6):
        nxt = Counter()
        paths = defaultdict(list)
        for (a, n, i), v in states.items():
            paths[a].append((n, i, v))
        for a, tab in paths.items():
            for n, i, v in tab:
                for l, j, z in tab:
                    if l + n > 131:
                        continue
                    frozen = int(i == j == 1)
                    chosen = int(i == 1 or j == 1)
                    weight = (v * z) << (chosen * 160 + frozen)
                    for k in range(3):
                        nxt[a + k, n + l + k, k] += weight
        states = nxt
    totals = defaultdict(Counter)
    for (target, size, root), word in states.items():
        if size not in SIZES:
            continue
        for index in range(64):
            count = word % 2**160
            word >>= 160
            m = index + int(root == 1)
            for loss in range(4):
                length = max(0, min(63, m - loss))
                totals[size, target][loss] += count * 2**loss * (68 // (68 - length))
        assert word == 0
    return totals


def ordinary():
    frequencies = ranks()
    totals = orientations()
    for key, cost in totals.items():
        cap = U5 if key == (129, 5) else U
        assert cost[0] <= cap
        for freq in frequencies:
            assert sum(v * cost[k + 1] for k, v in freq.items()) <= cap * sum(
                freq.values()
            )
    print(
        "mask maxima",
        [max(row[i] for row in totals.values()) for i in range(4)],
        flush=True,
    )


def root_sum():
    """Exclude short nonzero kernel vectors with the checked outer ellipsoid."""
    z = pow(7, (P - 1) // 256, P)
    assert pow(z, 128, P) == P - 1
    values = [(pow(z, j, P) - pow(z, -j, P)) % P for j in range(1, 65)]
    basis = lattice.kernel_basis(values, P)
    with FPLLL.precision(512):
        reduced = lattice.short_basis(basis * basis.transpose(), 18)
    n, budget, unit, *data = lattice.outer_bound(reduced, 1, 253)
    assert n == 64
    weights, caps = data[:n], data[n : 2 * n]
    mu = [data[(i + 2) * n : (i + 3) * n] for i in range(n)]
    nodes = 0

    def visit(i, left, error, sums):
        nonlocal nodes
        nodes += 1
        if i < 0:
            assert error == 0
            return
        width = isqrt(left // weights[i]) + error
        center = sums[i]
        lo = max(-caps[i], -((center + width) // unit))
        hi = min(caps[i], (width - center) // unit)
        if not error:
            lo = max(lo, 0)
        for x in range(lo, hi + 1):
            cost = weights[i] * max(0, abs(unit * x + center) - error) ** 2
            updated = [sums[j] + x * mu[i][j] for j in range(i)] if x else sums
            visit(i - 1, left - cost, error + abs(x), updated)

    visit(n - 1, budget, 0, [0] * n)
    print("root sum nodes", nodes, flush=True)


def histograms():
    """Count vectors by population through cost five at every size and target."""
    states = {(0, ((0, 0, 1),)): 1}
    for _ in range(5):
        nxt = Counter()
        for left, right, d, cost, freq in palette.join(states, 5):
            tab = palette.merge(left, right, d)
            if tab:
                nxt[cost, tab] += freq
        states = nxt
    indexed = {tab: {(u, s): w for u, s, w in tab} for _, tab in states}
    hist = defaultdict(Counter)
    for left, right, d, _, freq in palette.join(states, 5):
        counts = Counter()
        for a, b, mult in palette.choices(d):
            I = indexed[right]
            for u, s, w in left:
                for root in (0, 1, 2):
                    target = u + a + root
                    for size in SIZES:
                        z = I.get((u + a - b, size - root - s - a - b), 0)
                        if z:
                            counts[size, target] += W[root] * mult * w * z
        for key, count in counts.items():
            hist[key][count] += freq
    return hist


def caps(oriented=True):
    """Bound one vector by cost, saturating the recurrence at eight."""
    combine = palette.merge if oriented else qe.pole_palette_tail.merge_occupancies
    weight = W if oriented else (1, 1, 1)
    states = {0: ((0, 0, 1),)}
    for _ in range(6):
        maxima = [Counter() for _ in range(9)]
        for i, left in states.items():
            for j, right in states.items():
                for d in range(3):
                    entries = maxima[min(8, i + j + d)]
                    for u, s, w in combine(left, right, d):
                        entries[u, s] = max(entries[u, s], w)
        states = {
            i: tuple((u, s, w) for (u, s), w in tab.items())
            for i, tab in enumerate(maxima)
            if tab
        }
    out = defaultdict(Counter)
    for i, tab in states.items():
        for u, s, w in tab:
            for x in range(3):
                if s + x in SIZES:
                    out[s + x, u + x][i] += weight[x] * w
    return out


def top(hist, tail, slots):
    mass = 0
    for w, f in sorted(hist.items(), reverse=True):
        if w <= tail:
            break
        use = min(slots, 2 * f)
        mass += use * w
        slots -= use
        if not slots:
            break
    return (mass + slots * tail) // 512


def permitted(t):
    return int(t != 2)


def bracket(mark):
    """Doubled excess with one forbidden root at depth mark. Use 7 for no mark."""
    states = {(0, ((0, 0, 1),)): 1}
    marked = states
    for depth in range(6):
        nxt, nm = Counter(), Counter()
        for (i, left), x in marked.items():
            for (j, right), y in states.items():
                cap = min(2, 3 - i - j)
                if cap < 0:
                    continue
                by = defaultdict(list)
                for v, t, z in right:
                    by[v].append((t, z))
                for d in range(-cap, cap + 1):
                    out = Counter()
                    for a, b, mult in palette.choices(d):
                        if depth == mark:
                            mult = permitted(a) * W[b]
                        if not mult:
                            continue
                        for uu, s, w in left:
                            if depth == 5 and not 0 <= 7 - uu - a <= 2:
                                continue
                            for tt, z in by.get(uu + a - b, ()):
                                if depth == 5 and tt + s + a + b + 7 - uu - a != 130:
                                    continue
                                out[uu + a, s + tt + a + b] += mult * w * z
                    tab = tuple(sorted((a, b, w) for (a, b), w in out.items()))
                    if tab:
                        nm[i + j + abs(d), tab] += x * y
        if depth < 5:
            if mark > depth:
                nxt = nm
            else:
                for l, r, d, co, fr in palette.join(states, 3):
                    tab = palette.merge(l, r, d)
                    if tab:
                        nxt[co, tab] += fr
        states, marked = nxt, nm
    D = 0
    for (_, tab), fr in marked.items():
        w = sum(z * (permitted(7 - a) if mark == 6 else W[7 - a]) for a, b, z in tab)
        D += 2 * fr * max(0, w - TAU)
    return D


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert qe.P == P == qe.opposite.P == qe.pole_derivative.P
    assert B == 154095187621958656428822154526901524485
    ordinary()
    root_sum()
    error = qe.fourier()
    pole = 64 * qe.masks() * H
    assert qe.H == H and pole < B
    cap = caps()
    patterns = caps(False)
    assert set(patterns) == set(cap)
    assert set(cap) == set(product(SIZES, range(3, 13)))
    assert max(max(x.values()) for x in patterns.values()) == MASKS
    hist = histograms()
    key = (130, 7)
    assert palette.best(hist[key], 256 * B) == (
        15981,
        39450243506692381201180188937362166646904,
    )
    assert H // (2 * 15981) == 131
    print("histograms and tails", len(hist), len(cap), flush=True)

    def tail(k):
        return max((v for i, v in cap[k].items() if i >= 6), default=0)

    def labels(k, slots=J):
        return top(hist[k], tail(k), slots) + slots * MASKS * error

    def one(k):
        return max(cap[k].values()) // 512 + MASKS * error

    # A cost-three computation suffices once it exhausts the full excess.
    assert tail(key) < TAU
    excess = sum(2 * f * max(0, w - TAU) for w, f in hist[key].items())
    assert bracket(7) == excess
    marked = [bracket(i) for i in range(7)]
    print("marked excess", marked, flush=True)
    assert max(marked) == 2052091486024250987208707401593346956920
    avoid = Fraction(J * TAU + max(marked), 512) + J * MASKS * error
    large = 254 * H
    medium = 45 * H + 209 * HEAVY
    light = 254 * HEAVY

    def incidence(changes, bound=U):
        return Fraction(changes * bound + pole, 132)

    def heavy(changes, single):
        return Fraction(H * single + changes * U + pole, HEAVY)

    def many(size, single):
        limited = J * MASKS * (2 ** (254 - size - 46 - 9) + error)
        return limited + heavy(large, single) + incidence(large)

    cases = {}
    for size in SIZES:
        keys = [k for k in cap if k[0] == size]
        cases[size, "many"] = many(size, max(map(one, keys)))
        # At size 131 reserve the full canceled fiber in addition to 45 heavy ones.
        changes = 46 * H + 208 * HEAVY if size == 131 else medium
        cases[size, "other targets"] = max(
            labels(k) for k in keys if k != key
        ) + incidence(changes)
    assert max(one(k) for k in cap if k[0] == 131) < B
    half = (H // 2 + 131) // 132
    cases[130, "opposite, many"] = many(130, one(key)) + incidence(large, U5)
    cases[130, "opposite, half"] = (
        labels(key, half) + incidence(medium) + incidence(medium, U5)
    )
    extra = Fraction(medium * U5 + pole, H // 2)
    cases[130, "opposite, light"] = labels(key) + incidence(light) + extra
    cases[130, "opposite, marked"] = (
        avoid + incidence(medium) + heavy(medium, one(key)) + extra
    )
    for name, total in cases.items():
        assert total < B
        print(name, int(total))
    ceiling = int(max(cases.values()))
    assert ceiling == 154092469502010095427022271992516993020
    assert 131 * H + 131 == 549453955 and 256 * H - (131 * H + 130) == 524287870
    print("maximum, budget margin", ceiling, B - ceiling)


if __name__ == "__main__":
    verify()
