"""Full expansion phase for the second named half-rate cubic list."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: named_pole_transport.py")


from collections import Counter, defaultdict
from functools import cache
from itertools import product

if __package__:
    from .probe_named_cubic_opposite import PRIMES, children, choose_labels, pack
else:
    from probe_named_cubic_opposite import PRIMES, children, choose_labels, pack


def tables(depth, target, size, radius):
    """Group difference vectors with identical tables, up to the two root children."""
    modulus = 1 << depth
    leaf = tuple((a, b, a + b, a + b, 0, b, 1) for a, b in product(range(2), repeat=2))
    groups = Counter({(0, leaf): 1})
    for level in range(2, depth):
        weight = 1 << (level - 2) if level % 2 == 0 else modulus // 2
        right_scale = (1 << (depth + 2 - level)) - 1
        by_cost = defaultdict(list)
        for (cost, table), mult in groups.items():
            index = defaultdict(list)
            for u, v, t, r, e, bit, n in table:
                index[u, v].append((t, r, e, bit, n))
            by_cost[cost].append((mult, index))
        groups = Counter()
        for subtotal in range(radius + 1):
            for i, left in by_cost.items():
                j = subtotal - i
                if j not in by_cost:
                    continue
                right = by_cost[j]
                for (mx, x), (my, y) in product(left, right):
                    out = defaultdict(Counter)
                    for u, v in x.keys() & y.keys():
                        options = [
                            (a, b)
                            for a, b in product(range(2), repeat=2)
                            if max(u + a, v + b)
                            <= target
                            <= min(u + a, v + b) + depth - level
                        ]
                        for (t, r, e, bit, n), (k, s, f, flag, m) in product(
                            x[u, v], y[u, v]
                        ):
                            diff = r - s
                            if i + j + abs(diff) > radius or t + k > size:
                                continue
                            phase = right_scale * f - e
                            sign = bit + flag + r
                            for a, b in options:
                                if t + k + a + b <= size:
                                    key = (
                                        u + a,
                                        v + b,
                                        t + k + a + b,
                                        a + b,
                                        (phase + (a - b) * weight) % modulus,
                                        (sign + b) % 2,
                                    )
                                    out[diff][key] += n * m
                    for diff, counts in out.items():
                        cost = subtotal + abs(diff)
                        if level == depth - 1:
                            yield subtotal, cost, counts, mx * my
                        else:
                            groups[cost, pack(counts)] += mx * my


def histogram(depth, target, size, radius, residue):
    """Match complementary sizes and phases at the top without expanding all pairs."""
    assert depth >= 4 and depth % 2 == 0
    modulus = 1 << depth
    # Each pair of final subtrees has a side of cost at most radius/2.
    # Process those first, then stream the rest without storing their tables.
    hist = Counter()
    low = defaultdict(list)

    def join(x, y, cost, mult):
        counts = Counter()
        for key in x.keys() & y.keys():
            for (r, bit, n), (s, flag, m) in product(x[key], y[key]):
                if cost + abs(r - s) <= radius:
                    counts[r - s, bit ^ flag] += n * m
        for population in counts.values():
            hist[population] += mult

    def top(cost, table, mult):
        x, y = defaultdict(list), defaultdict(list)
        for (u, v, t, r, e, bit), n in table.items():
            a, b = target - u, target - v
            x[u, v, t, e].append((r, (bit + b + r) % 2, n))
            phase = ((a - b) * (modulus // 4) + 3 * e - residue) % modulus
            y[u, v, size - t - a - b, phase].append((r, bit, n))
        for j in range(radius - cost + 1):
            for mx, lhs, rhs in low.get(j, ()):
                join(x, rhs, cost + j, mult * mx)
                join(lhs, y, cost + j, mult * mx)
        if cost * 2 <= radius:
            join(x, y, 2 * cost, mult**2)
            low[cost].append((mult, x, y))

    pending = []
    for minimum, cost, table, mult in tables(depth, target, size, radius):
        # Tables arrive in order of child cost sum. A large child sum
        # guarantees that all low-cost tables have already arrived.
        if cost * 2 <= radius:
            top(cost, table, mult)
        elif minimum * 2 <= radius:
            pending.append((cost, table, mult))
        else:
            top(cost, table, mult)
    for args in pending:
        top(*args)
    return hist


def direct():
    """Order 32 control. Expand each actual selected node to leaves independently."""
    N = 32

    @cache
    def selections(j, u):
        if u < 0:
            return ()
        if j % 2:
            return ((j,),) if u == 1 else ((),) if u == 0 else ()
        l, r = children(j, N)
        return tuple(
            ((j,) if b else ()) + a + c
            for b in range(2)
            for a in selections(l, u - b)
            for c in selections(r, u - b)
        )

    @cache
    def phase(j):
        return 0 if j % 2 else j + sum(phase(x) for x in children(j, N))

    def label(T, j):
        b = int((-j) % N in T)
        occupancy = b + int(j % N in T)
        if j % 2:
            return occupancy, b, ()
        l, r = -j // 2, N // 2 - j // 2
        x, s, a = label(T, l)
        y, t, c = label(T, r)
        return occupancy, (s + t + b + x) % 2, (x - y,) + a + c

    total = 0
    for target in range(1, 5):
        census = defaultdict(Counter)
        for a, b in product(*(selections(j, target) for j in children(N // 2, N))):
            T = frozenset(a + b)
            _, sign, diffs = label(T, N // 4)
            residue = sum(phase(j) for j in T) % N
            assert residue % 2 == 0
            census[len(T), residue // 2][diffs, sign] += 1
            total += 1
        for (size, res), counts in census.items():
            assert histogram(4, target, size, N, res) == Counter(counts.values())
    assert total == 3853


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    direct()
    n = 2**30
    p = PRIMES[1]
    budget = p // 2**128
    assert (p - 1) % n == 0 and budget == 2**31
    h = n // 128
    hist = histogram(6, 3, 68, 4, 32)
    assert (
        sum(hist.values()) == 38170
        and sum(k * v for k, v in hist.items()) == 4507587942
    )
    assert max(hist) == 1431388
    labels, mass = choose_labels(hist, budget)
    assert (labels, mass) == (10237, 2147508716)
    gain = h // labels
    assert gain == 819 and mass - budget == 25068
    errors = n - (68 * h + h - 1 + gain)
    assert errors == 494927054
    print(
        "labels, messages, extra sites, first failure ceiling",
        labels,
        mass,
        gain,
        errors,
    )


if __name__ == "__main__":
    verify()
