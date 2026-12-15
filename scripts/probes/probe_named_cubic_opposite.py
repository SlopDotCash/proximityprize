"""Cubic locators with a partial opposite fibre. See named-cubic-opposite.md.

All production counts are integers. No full-size word enumeration is needed.
Use --phase32 for the refined half-rate count on the second prime.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import product

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
)


def pack(counts):
    return tuple(sorted((*key, number) for key, number in counts.items()))


def grouped_tables(depth, target, size, radius, modulus):
    """Group by cost and count table, with separate sign and phase slots."""
    # A record is (oriented path counts v,w, size, node occupancy,
    #             normalized phase S/2, sign bit, population).
    leaf = tuple((a, b, a + b, a + b, 0, b, 1) for a, b in product(range(2), repeat=2))
    groups = Counter({(0, leaf): 1})
    for level in range(2, depth):
        indexed = defaultdict(list)
        for (cost, table), mult in groups.items():
            data = defaultdict(list)
            for v, w, i, r, e, bit, n in table:
                data[v, w].append((i, r, e, bit, n))
            indexed[cost].append((mult, data))
        groups = Counter()
        weight = (1 << (level - 2)) if level % 2 == 0 else 0
        right_scale = (1 << (depth + 2 - level)) - 1
        for i, left in indexed.items():
            for j in range(radius - i + 1):
                for (mx, x), (my, y) in product(left, indexed.get(j, ())):
                    out = defaultdict(Counter)
                    for v, w in x.keys() & y.keys():
                        for row, other in product(x[v, w], y[v, w]):
                            t, r, e, bit, n = row
                            k, s, f, flag, m = other
                            diff = r - s
                            if i + j + abs(diff) > radius or t + k > size:
                                continue
                            for a in range(min(2, target - v + 1)):
                                for b in range(min(2, target - w + 1)):
                                    if t + k + a + b > size:
                                        continue
                                    # Only depth - level ancestors can still contribute.
                                    if min(v + a, w + b) + depth - level < target:
                                        continue
                                    phase = (
                                        (a - b) * weight - e + right_scale * f
                                    ) % modulus
                                    sign = (bit + flag + b + r) % 2
                                    key = (
                                        v + a,
                                        w + b,
                                        t + k + a + b,
                                        a + b,
                                        phase,
                                        sign,
                                    )
                                    out[diff][key] += n * m
                    for diff, counts in out.items():
                        groups[i + j + abs(diff), pack(counts)] += mx * my
    return groups


def populations(depth, target, size, radius, modulus, residue):
    """Count signed labels for a prescribed residue of S/2 at the top."""
    assert depth >= 4 and modulus in (2, 8, 32)
    assert (1 << (depth - 1)) % modulus == 0  # Odd internal levels vanish.
    groups = grouped_tables(depth, target, size, radius, modulus)
    left, right = defaultdict(list), defaultdict(list)
    weight = (1 << (depth - 2)) if depth % 2 == 0 else 0
    for (cost, table), mult in groups.items():
        x, y = defaultdict(list), defaultdict(list)
        for v, w, t, r, e, bit, n in table:
            a, b = target - v, target - w
            if a not in (0, 1) or b not in (0, 1):
                continue
            # Index both tables by the left state's size and phase.
            x[v, w, t, e].append((r, (bit + b + r) % 2, n))
            phase = ((a - b) * weight + 3 * e - residue) % modulus
            y[v, w, size - t - a - b, phase].append((r, bit, n))
        if x:
            left[cost].append((mult, x))
            right[cost].append((mult, y))

    hist = Counter()
    for i, lhs in left.items():
        for j in range(radius - i + 1):
            for (mx, x), (my, y) in product(lhs, right.get(j, ())):
                counts = Counter()
                for key in x.keys() & y.keys():
                    for (r, bit, n), (s, flag, m) in product(x[key], y[key]):
                        if i + j + abs(r - s) <= radius:
                            counts[r - s, bit ^ flag] += n * m
                for number in counts.values():
                    hist[number] += mx * my
    return hist


def choose_labels(histogram, threshold):
    """Take whole signed labels in decreasing order of population until strictly above."""
    labels = mass = 0
    for weight, mult in sorted(histogram.items(), reverse=True):
        take = min(mult, (threshold - mass) // weight + 1)
        labels += take
        mass += weight * take
        if mass > threshold:
            return labels, mass
    raise ValueError("insufficient population")


def children(j, order):
    assert j and j % 2 == 0
    b = (order - j) // 2
    return b, b + order // 2


def direct_checks():
    """Build explicit ordered supports at order 32, without grouped tables."""
    order = 32
    depth = 4

    @cache
    def supports(j, u):
        if u < 0:
            return ()
        if j % 2:
            return ((j,),) if u == 1 else ((),) if u == 0 else ()
        left, right = children(j, order)
        return tuple(
            ((j,) if bit else ()) + l + r
            for bit in range(2)
            for l in supports(left, u - bit)
            for r in supports(right, u - bit)
        )

    @cache
    def weight(j):
        return 0 if j % 2 else j + sum(weight(i) for i in children(j, order))

    def occupancy(nodes, j):
        return int(j in nodes) + int(order - j in nodes)

    def labels(nodes, level, scale):
        j = scale * 2 ** (level - 1) % order
        occ = occupancy(nodes, j)
        second = int(order - j in nodes)
        if level == 1:
            return occ, second, (), ()
        left, right = -scale, ((1 << (depth + 2 - level)) - 1) * scale
        r, a, dl, il = labels(nodes, level - 1, left)
        s, b, dr, ir = labels(nodes, level - 1, right)
        left_index = left * 2 ** (level - 2) % order
        return (
            occ,
            (a + b + second + r) % 2,
            (r - s,) + dl + dr,
            (left_index,) + il + ir,
        )

    count = 0
    phase_examples = []
    for u in range(1, depth + 1):
        direct = defaultdict(Counter)
        for l, r in product(*(supports(j, u) for j in children(order // 2, order))):
            nodes = frozenset(l + r)
            t = len(nodes)
            assert len(l) + len(r) == t and not {0, order // 2} & nodes
            _, bit, delta, indices = labels(nodes, depth, 1)
            phase = sum(weight(j) for j in nodes) % order
            assert phase % 2 == 0
            count += 1
            for modulus in (2, 8):
                direct[t, modulus, phase // 2 % modulus][delta, bit] += 1
            phase_examples.append((u, t, phase, nodes, bit, delta, indices))
        for (size, modulus, residue), counts in direct.items():
            exact = Counter(counts.values())
            assert exact == populations(depth, u, size, 2 * order, modulus, residue)

    assert count == 3853
    for p in PRIMES:
        g = next(
            pow(a, (p - 1) // order, p)
            for a in range(2, 100)
            if pow(a, (p - 1) // 2, p) == p - 1
        )
        assert pow(g, order // 2, p) == p - 1
        roots = [pow(g, j, p) for j in range(order)]
        c = {
            j: (1 + roots[j]) * pow(1 - roots[j], -1, p) % p
            for j in range(1, order)
            if j != order // 2
        }
        remainders = {}
        for u, t, phase, nodes, bit, delta, indices in phase_examples:
            # Multiply directly and evaluate the signed ratio before reducing.
            f = [1]
            for j in nodes:
                f = [(b - roots[j] * a) % p for a, b in zip(f + [0], [0] + f)]
            opposite = sum((-1) ** j * a for j, a in enumerate(f)) % p
            ratio = (-1) ** (bit + t) * pow(c[order // 4], t + sum(delta), p)
            for j, diff in zip(indices, delta):
                ratio = ratio * pow(c[j], diff, p) % p
            assert opposite == ratio * sum(f) % p
            f += [0] * max(0, 4 - len(f))
            for j in range(len(f) - 1, 3, -1):
                f[j - 3] = (f[j - 3] + f[j]) % p
            key = u, t, phase
            assert remainders.setdefault(key, f[:4]) == f[:4]
    print("order 32, both primes, direct supports checked:", count)


def envelope(depth, a, b):
    """Maximum weighted count at fixed paths and differences, scaled to integers."""
    table = {(0, 0, 0): 1}
    for _ in range(depth):
        next_table = Counter()
        for (v, w, _), count in table.items():
            for x, y in product(range(2), repeat=2):
                weight = a ** (x + y) * b ** (2 - x - y)
                next_table[v + x, w + y, x + y] += weight * count**2
        table = next_table
    total = Counter()
    for (v, w, _), count in table.items():
        total[v, w] += count
    return max(total.values())


def envelope_checks():
    """All nonuniform profiles on 14 sites, followed by the sponsor obstruction."""
    a, b = 699, 986
    profiles = Counter()
    for bits in product(range(2), repeat=14):
        pairs = [(0, 0)] + list(zip(bits[::2], bits[1::2]))
        paths = tuple(
            pairs[i][s] + pairs[i // 2][s] + pairs[1][s]
            for i in range(4, 8)
            for s in (0, 1)
        )
        diffs = tuple(sum(pairs[2 * i]) - sum(pairs[2 * i + 1]) for i in range(1, 4))
        profiles[paths, diffs] += a ** sum(bits) * b ** (14 - sum(bits))
    assert max(profiles.values()) == envelope(3, a, b)

    bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    cap = envelope(8, a, b) // (a**132 * b**378)
    assert cap == 4327359019989829924225116582
    assert (bls // 2**128) // (2**21 * cap) + 1 == 16980
    print("order 512, quarter rate, fixed paths and differences, bound:", cap)


def phase32():
    """Refine the second half-rate witness without running the other profiles."""
    n, order = 2**30, 128
    budget = PRIMES[1] // 2**128
    assert budget == 2**31 and (PRIMES[1] - 1) % n == 0
    classes = order // (2 * 32)
    hist = populations(6, 3, 68, 4, 32, 0)
    labels, mass = choose_labels(hist, classes * budget)
    h = n // order
    words = (mass + classes - 1) // classes
    gain = h // labels
    errors = n - (68 * h + h - 1 + gain)
    assert (labels, mass, classes) == (10246, 4295241044, 2)
    assert (words, gain, errors) == (2147620522, 818, 494927055)
    assert words > budget and labels * gain <= h
    heading = "rate, field, labels, mass, words, gain, errors:"
    print(heading, 2, 2, labels, mass, words, gain, errors)


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--phase32", action="store_true", help="run only the finer half-rate census"
    )
    if parser.parse_args().phase32:
        phase32()
        return
    direct_checks()
    envelope_checks()
    n = 2**30
    for rate, order, u, radius, modulus, expected in (
        (
            2,
            128,
            3,
            4,
            8,
            ((4, 3658, 8590578192, 494925580), (0, 10259, 17180366814, 494927056)),
        ),
        (
            8,
            256,
            1,
            6,
            2,
            ((0, 167182, 68719497910, 918552552), (0, 523468, 137439067406, 918552569)),
        ),
    ):
        h = n // order
        size = order // rate + 4
        depth = order.bit_length() - 2
        by_residue = {}
        for index, p in enumerate(PRIMES):
            budget = p // 2**128
            assert budget == 2 ** (30 + index) and (p - 1) % n == 0
            residue = expected[index][0]
            if residue not in by_residue:
                by_residue[residue] = populations(
                    depth, u, size, radius, modulus, residue
                )
            classes = order // (2 * modulus)
            labels, mass = choose_labels(by_residue[residue], classes * budget)
            words = (mass + classes - 1) // classes
            gain = h // labels
            error = n - ((size + 1) * h - 1 + gain)
            assert words > budget and 0 < labels * gain <= h
            assert (residue, labels, mass, error) == expected[index]
            print(
                "rate, field, labels, mass, words, gain, errors:",
                rate,
                index + 1,
                labels,
                mass,
                words,
                gain,
                error,
            )


if __name__ == "__main__":
    main()
