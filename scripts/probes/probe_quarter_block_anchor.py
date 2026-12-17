#!/usr/bin/env python3
"""Quarter-rate MCA block-palette certificate (standard-library integers).

See docs/research/proximity-gap/quarter-block-anchor.md. The census is an
external exact computation, not a Lean proof. No finite-field sampling is
used to infer the production claim. Peak virtual memory is capped at 12 GiB.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
import resource

WIDTH, SIZE, FIBER = 128, 66, 2**22
SLOTS = 3 * FIBER // 8
MASK = (1 << (WIDTH * (SIZE + 1))) - 1
DIGIT = (1 << WIDTH) - 1
CHOICES = (1, 2, 1)
THRESHOLD = 3 * 10**33
EXPECTED = (
    25436982238780918602563926571219840777384,
    6360963584527842443141339068865989591020,
    2344299355263186141938056329065632044,
    545875154981199429388397896496580652,
)
RAW_UPPER = (
    25443854338111369772565356275463958364080,
    13734881339330796343642924857907404913392,
)
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
PREVIOUS = 67080335775319950793255579884657789532758641070433297760349027955616528728064
EXAMPLE = 19131 * 2**241 + 1
ROOT = 50501573366743570895094212487616697299313735170020736931222638109214104339997


def unpack(poly):
    return tuple((poly >> (WIDTH * i)) & DIGIT for i in range(SIZE + 1))


def block(left, right, mode):
    """Four leaves, with targets (left,left,right,right), inherited sum h."""
    result = []
    for h in range(5):
        poly = 0
        for z, x, y in product(range(3), repeat=3):
            a, b = left - x - z - h, right - y - z - h
            if min(a, b) < 0 or max(a, b) > 2:
                continue
            if mode == "opposite" and abs(left - right - 2 * (x - y)) > 1:
                continue
            weight = CHOICES[z] * CHOICES[x] * CHOICES[y]
            weight *= (CHOICES[a] * CHOICES[b]) ** (1 if mode == "quarter" else 2)
            poly += weight << (WIDTH * (z + x + y + 2 * (a + b)))
        result.append(poly & MASK)
    return tuple(result)


def join(left, right):
    return tuple(
        sum((left[h + x] * right[h + x] * CHOICES[x]) << (WIDTH * x)
            for x in range(3) if h + x < 5) & MASK
        for h in range(5)
    )


def unordered_pairs(states):
    for i, (left, w) in enumerate(states):
        for j in range(i + 1):
            right, v = states[j]
            yield left, right, w * v * (1 + (i != j))


def convolution_at_size(left, right):
    return sum(x * y for x, y in zip(left, reversed(right)))


def census():
    modes = ("raw", "opposite", "quarter")
    states = [(tuple(block(l, r, mode) for mode in modes), 1 + (l != r))
              for l in range(1, 5) for r in range(max(1, l - 1), l + 1)]
    assert len(states) == 7 and sum(w for _, w in states) == 10
    for level, count in enumerate((28, 406, 82621), 1):
        states = [(tuple(join(a, b) for a, b in zip(p, q)), w)
                  for p, q, w in unordered_pairs(states)]
        assert len(states) == count
        assert sum(w for _, w in states) == 10**(2**level)
    # Each half contains only 126 sites. All coefficients in a packed product
    # are < 2^126, so base 2^128 has no carries. Unpack BEFORE the final product.
    states = [(tuple(unpack(a[0]) for a in p), w) for p, w in states]
    envelope = tuple(max(p[0][i] for p, _ in states) for i in range(SIZE + 1))
    states = [(p, w) for p, w in states
              if convolution_at_size(p[0], envelope) >= THRESHOLD]
    assert len(states) == 1059
    result = []
    for p, q, w in unordered_pairs(states):
        raw = convolution_at_size(p[0], q[0])
        if raw < THRESHOLD:
            continue
        opposite, quarter = (convolution_at_size(a, b) for a, b in zip(p[1:], q[1:]))
        assert 0 <= max(opposite, quarter) <= raw
        result.append((4 * raw - 2 * opposite - 4 * quarter, w, raw, opposite, quarter))
    return result


def take_rows(rows, count, key=0):
    totals = [0, 0, 0, 0]
    for row in sorted(rows, key=lambda x: (x[key], x), reverse=True):
        score, weight, raw, opposite, quarter = row
        take = min(count, weight)
        count -= take
        totals = [x + take * y for x, y in zip(totals, (score, raw, opposite, quarter))]
        if not count:
            return tuple(totals), row
    raise AssertionError("Insufficient retained signatures")


def small_control():
    """Independent enumeration of all oriented masks on fourteen sites."""
    nodes = (4, 2, 14, 1, 15, 7, 9)
    sites = tuple(j for x in nodes for j in (x, 32 - x))
    observed = defaultdict(Counter)
    for bits in range(1 << 14):
        chosen = {sites[i] for i in range(14) if bits >> i & 1}
        z, x, y, a, aa, b, bb = [int(j in chosen) + int(32 - j in chosen) for j in nodes]
        if a != aa or b != bb:
            continue
        left, right = z + x + a, z + y + b
        opposite = abs((z + y + aa) - (z + x + bb)) <= 1
        quarter = all((j in chosen) == ((j + 16) % 32 in chosen) for j in sites if j % 2)
        for mode, ok in zip(("raw", "opposite", "quarter"), (True, opposite, quarter)):
            if ok:
                observed[left, right, mode][len(chosen)] += 1
    for left in range(1, 5):
        for right in range(max(1, left - 1), left + 1):
            for mode in ("raw", "opposite", "quarter"):
                for h, value in enumerate(block(left, right, mode)):
                    actual = observed[left - h, right - h, mode]
                    expected = sum(v << (WIDTH * k) for k, v in actual.items())
                    assert value == expected


def mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def locator(roots, p):
    out = [1]
    for x in roots:
        out = mul(out, [-x % p, 1], p)
    return out


def evaluate(poly, x, p):
    out = 0
    for c in reversed(poly):
        out = (out * x + c) % p
    return out


def interpolate(points, p):
    out = [0] * len(points)
    for i, (x, y) in enumerate(points):
        others = [a for j, (a, _) in enumerate(points) if i != j]
        basis = locator(others, p)
        scale = y * pow(evaluate(basis, x, p), -1, p) % p
        out = [(a + scale * b) % p for a, b in zip(out, basis)]
    return out


def physical_control(p):
    """Direct polynomial and independent interpolation check; no extrapolation."""
    generator = next(x for x in range(2, p) if pow(x, 32, p) == p - 1 and pow(x, 64, p) == 1)
    domain = [pow(generator, i, p) for i in range(64)]
    quotient = [pow(generator, 4 * i, p) for i in range(16)]
    anchors = set(quotient[::4])
    groups = defaultdict(list)
    for support in combinations([x for x in quotient if x not in anchors], 6):
        loc = locator(support, p)
        # (Y^6 + c - L)/Y, degree at most four.
        groups[loc[0]].append((support, [(-x) % p for x in loc[1:-1]]))
    c, family = max(groups.items(), key=lambda item: (len(item[1]), item[0]))
    target = {a: Counter(evaluate(f, a, p) for _, f in family).most_common(1)[0][0]
              for a in sorted(anchors)}
    family = [(s, f) for s, f in family if any(evaluate(f, a, p) == v for a, v in target.items())]
    assigned = {a: next(x for x in domain if pow(x, 4, p) == a) for a in anchors}
    zeros = [x for x in domain if pow(x, 4, p) in anchors and x not in assigned.values()][:3]
    H = locator(zeros, p)
    z = max((a for a in range(p) if a not in quotient),
            key=lambda a: len({evaluate(f, a, p) for _, f in family}))
    labels = {evaluate(f, z, p) for _, f in family}
    assert len(labels) >= 2
    U, W = {}, {}
    for x in domain:
        y = pow(x, 4, p)
        value = (pow(y, 6, p) + c) * pow(y, -1, p) % p
        if y in anchors and assigned[y] == x:
            value = target[y]
        W[x] = evaluate(H, x, p) * pow((y - z) % p, -1, p) % p
        U[x] = W[x] * value % p
    for support, f in family:
        fz = evaluate(f, z, p)
        # Independent interpolation constructs the degree-three divided difference.
        pts = [(a, (evaluate(f, a, p) - fz) * pow((a - z) % p, -1, p) % p)
               for a in quotient[:4]]
        divided = interpolate(pts, p)
        lifted = [0] * (4 * (len(divided) - 1) + 1)
        lifted[::4] = divided
        word = mul(H, lifted, p)
        assert len(word) <= 16
        hits = [x for x in domain if evaluate(word, x, p) == (U[x] - fz * W[x]) % p]
        assert len(hits) >= 28
        direction = interpolate([(x, W[x]) for x in hits[:16]], p)
        assert any(evaluate(direction, x, p) != W[x] for x in hits[16:])
    print("physical control", p, "members", len(family), "distinct labels", len(labels))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    limit = 12 * 1024**3
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (min(limit, hard) if hard >= 0 else limit, hard))
    small_control()
    # A complete Lucas witness, separately proved in QuarterBlockAnchorPrime.lean.
    assert 19131 == 3 * 7 * 911 and all(911 % d for d in range(2, 31))
    assert pow(10, EXAMPLE - 1, EXAMPLE) == 1
    assert all(pow(10, (EXAMPLE - 1) // v, EXAMPLE) != 1 for v in (2, 3, 7, 911))
    assert pow(ROOT, 2**29, EXAMPLE) == EXAMPLE - 1
    assert pow(ROOT, 2**30, EXAMPLE) == 1
    for p in (257, 769, 1153):
        physical_control(p)
    if args.controls_only:
        return
    rows = census()
    totals, last = take_rows(rows, SLOTS)
    assert totals == EXPECTED
    assert last[0] > 4 * THRESHOLD  # discarded rows cannot beat the selected score
    union, raw, opposite, quarter = totals
    assert union == 4 * raw - 2 * opposite - 4 * quarter
    common = (union + 127) // 128
    cutoff = (common - 18) * 2**128
    assert common == 198726423740475926582530676337655006074
    assert PREVIOUS < cutoff < 2**256
    assert PREVIOUS < EXAMPLE < cutoff
    assert 4 * (FIBER - 2 * SLOTS) >= FIBER - 1
    assert 2**30 - (66 * FIBER + FIBER - 1 + 1) == 792723456
    # Linear collision inequality at the lower endpoint, with positive slope.
    assert 32 * common < 19 * 2**128
    assert 32 * common * (2**126 + 18) < 19 * (2**254 - 256)
    for gain in (1, 2):
        best, boundary = take_rows(rows, SLOTS // gain, key=2)
        assert boundary[2] > THRESHOLD  # certifies completeness of this raw maximum
        assert 4 * best[1] == RAW_UPPER[gain - 1]
    assert RAW_UPPER[0] < 128 * 2**128
    assert RAW_UPPER[1] < 128 * (BLS // 2**128)
    print("union, raw, opposite, quarter:", *totals)
    print("common product class:", common)
    print("strict prime cutoff:", cutoff)
    print("increase of cutoff:", cutoff - PREVIOUS)
    print("raw averaging caps:", *RAW_UPPER)


if __name__ == "__main__":
    main()
