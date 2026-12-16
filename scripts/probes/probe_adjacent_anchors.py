#!/usr/bin/env python3
"""Check the two adjacent-anchor lists on the named benchmark primes.

Run with Python 3.12 and a C++20 compiler with unsigned 128-bit integers.
The default computes the selection from scratch and verifies it by counting
every incidence. --selection replays a saved selection without the optimizer.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser, ArgumentTypeError
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
from random import Random
from struct import Struct
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .probe_list_quotients_transfer import P1, P2, certify
else:
    from probe_list_quotients_transfer import P1, P2, certify

ORDER = 128
DEGREE = 9
LENGTH = 2**30
FIBRE = LENGTH // ORDER
RESERVED = tuple(a for a in range(ORDER) if a % 16 in (0, 1))
ORDINARY = tuple(j for j in range(ORDER) if j not in RESERVED)
# Prime, generator, gain, cutoff, pool sizes, selected tags, size of one
# rank table including its zero slot, total tags, slack, errors, digest.
CASES = {
    "first": (P1, 3, 14, 10000, (785376, 720157), {0: 599186, 1: 531183, 17: 517393},
              1100001, 8987792, 33, 989855731,
              "e10806c8aaf68cbd8108a1822a49b548bec00fc56f33100aae1cb5850e842d74"),
    "second": (P2, 37, 5, 8000, (1901224, 1605591), {0: 1602185, 1: 1551688, 17: 1535398},
               2400001, 25165824, 1, 989855740,
               "2719110b6fbea22c700ec3852f9c9fdd5c375b8116d102520a68044017fd2ba1"),
}
BITS = 56
TRUNCATE = (1 << (BITS * (DEGREE + 1))) - 1


def write_pool(path, anchor, cutoff, sizes_expected):
    """Write packed labelled paths. Each group of eight leaves occupies 32 bits."""
    blocked = {(r - anchor) % ORDER for r in RESERVED}
    assert set(range(0, ORDER, 16)) <= blocked
    assert comb(ORDER, DEGREE) < 1 << BITS

    def tree(j):
        capacity = (j not in blocked) + (ORDER - j not in blocked)
        if j % 2:
            return (capacity,)
        return capacity, tree(j // 2), tree((ORDER - j) // 2)

    @lru_cache(None)
    def options(subtree):
        # The digit of index i counts subsets of i sites. The coefficient
        # bound above precludes a carry in any retained digit.
        cap = subtree[0]
        if len(subtree) == 1:
            return 1, {i: comb(cap, i) << (BITS * i) for i in range(cap + 1)}
        width, left = options(subtree[1])
        _, right = options(subtree[2])
        ones = ((1 << (8 * width)) - 1) // 15
        out = defaultdict(int)
        for a, x in left.items():
            for b, y in right.items():
                weight = (x * y) & TRUNCATE
                if not weight:
                    continue
                digit = a + (b << (4 * width))
                for k in range(cap + 1):
                    value = (weight * comb(cap, k) << (k * BITS)) & TRUNCATE
                    if not value:
                        break
                    out[digit + k * ones] += value
        return width * 2, out

    @lru_cache(None)
    def groups(subtree):
        width, profiles = options(subtree)
        assert width == 8
        by_weight = defaultdict(list)
        for sig, w in profiles.items():
            parity = (sig & 0x11111111).bit_count() % 2
            by_weight[w, parity].append(sig)
        out = defaultdict(list)
        for (w, parity), signatures in by_weight.items():
            minimum = ((w & -w).bit_length() - 1) // BITS
            out[minimum].append((w, parity, signatures))
        return out

    blocks = [groups(tree(j)) for j in (8, 56, 24, 40)]
    record = Struct("<4I")
    number = 0
    with path.open("wb") as output:
        for sizes in product(range(DEGREE + 1), repeat=4):
            if sum(sizes) > DEGREE:
                continue
            choices = (tab.get(i, ()) for tab, i in zip(blocks, sizes, strict=True))
            for row in product(*choices):
                if sum(p for _, p, _ in row) % 2 != (3 - DEGREE * anchor) % 2:
                    continue
                score = (prod(w for w, _, _ in row) & TRUNCATE) >> (DEGREE * BITS)
                if score < cutoff:
                    continue
                for signature in product(*(entries for _, _, entries in row)):
                    output.write(record.pack(*signature))
                    number += 1
    assert number == sizes_expected[anchor]
    assert path.stat().st_size == record.size * number
    print(f"Anchor {anchor} generated {number:,} unsigned signatures.", flush=True)


def locator(roots, p):
    result = [1]
    for x in roots:
        extended = [0] + result
        for i, c in enumerate(result):
            extended[i] = (extended[i] - x * c) % p
        result = extended
    return result


def evaluate(coeff, x, p):
    y = 0
    for c in reversed(coeff):
        y = (y * x + c) % p
    return y


def representative(a):
    return 0 if a % 16 == 0 else a % 32


def normalizer(a):
    return next(u for u in range(1, ORDER, 16)
                if (u * (3 - DEGREE * a) - 3 + DEGREE * representative(a)) % ORDER == 0)


def controls(case):
    """Check the named prime, the three charts and a physical 4,096-site list."""
    p, generator, gain, _, _, counts, _, slots, slack, errors, _ = CASES[case]
    g = certify(p)
    assert g == generator
    assert p // 2**128 == 2**(30 if case == "first" else 31)
    assert (p - 1) % LENGTH == 0
    root = pow(g, (p - 1) // LENGTH, p)
    assert pow(root, LENGTH // 2, p) == p - 1
    xi = pow(root, FIBRE // 2, p)
    zeta = xi * xi % p
    assert pow(zeta, 64, p) == p - 1
    labels = [pow(zeta, j, p) for j in range(ORDER)]
    factors = [pow(xi, 64 - j, p) * (1 - labels[j]) % p for j in range(ORDER)]
    for j in range(1, 64):
        assert factors[j] == factors[128 - j]
        if not j % 2:
            assert factors[j] == factors[j // 2] * factors[64 - j // 2] % p
    for a in RESERVED:
        u = normalizer(a)
        v = pow(u, -1, ORDER)
        assert v % 2 == 1 and all((a + v * (u * (j - a) % ORDER) - j) % ORDER == 0
                                  for j in range(ORDER))
        assert {((j - a) * u + representative(a)) % 128 for j in RESERVED} == set(RESERVED)
    for u in range(1, ORDER, 16):
        shift = (1 - u) * 3 * pow(DEGREE, -1, ORDER)
        assert {(u * j + shift) % ORDER for j in RESERVED} == set(RESERVED)
    assert Counter(map(representative, RESERVED)) == {0: 8, 1: 4, 17: 4}
    assert sum(counts[representative(i)] for i in RESERVED) == slots
    assert gain * max(counts.values()) <= FIBRE
    assert gain * slots + FIBRE - 1 == 16 * FIBRE - slack
    assert LENGTH - (10 * FIBRE - 1 + gain) == errors

    # Two different supports sharing an anchor value, then one further
    # support per remaining anchor. Verify full words on a smaller lift
    # in the same prime field, using all 128 quotient values.
    rng = Random(1282413)

    def complete(fixed, avoid=()):
        while True:
            partial = fixed + rng.sample([x for x in ORDINARY if x not in fixed and x not in avoid],
                                         DEGREE - 1 - len(fixed))
            last = (3 - sum(partial)) % ORDER
            if last in ORDINARY and last not in partial and last not in avoid:
                return partial + [last]

    first = [2, 7, 124, 123]
    reflected = [128 - i for i in first]
    t = complete(first, reflected)
    samples = [(0, t), (0, reflected + t[4:])]
    samples.extend((a, complete([])) for a in RESERVED if a)
    size = 32
    n = ORDER * size
    scale = pow(root, LENGTH // n, p)
    grid = [pow(scale, j, p) for j in range(n)]
    common = locator((grid[128 * i + 1] for i in range(gain, size)), p)
    # Distribute the other common roots on a second reserved fibre.
    other = locator((grid[128 * i + 16] for i in range(gain, 2 * gain - 1)), p)
    common_values = [evaluate(common, x, p) * evaluate(other, x, p) % p for x in grid]
    assert sum(v == 0 for v in common_values) == size - 1
    constant = -labels[3] % p
    serving = {}
    words = set()
    for a, sites in samples:
        assert len(set(sites)) == DEGREE and not set(sites).intersection(RESERVED)
        polynomial = locator([labels[i] for i in sites], p)
        assert polynomial[0] == constant and polynomial[-1] == 1
        q = [-x % p for x in polynomial[1:-1]]
        assert (len(q) - 1) * size + size - 1 < 8 * size
        tag = evaluate(polynomial, labels[a], p)
        assert serving.setdefault(a, tag) == tag
        words.add(tuple(q))
    assert len(words) == len(samples)
    centre = []
    for j, scale_value in enumerate(common_values):
        i = j % ORDER
        y = labels[i]
        val = serving[i] if i in serving and j // ORDER < gain else 0
        centre.append(scale_value * (pow(y, 9, p) + constant - val) * pow(y, -1, p) % p)
    for q in words:
        hits = sum(scale_value * evaluate(q, labels[j % ORDER], p) % p == centre[j]
                   for j, scale_value in enumerate(common_values))
        assert hits >= 10 * size - 1 + gain
    print(f"{case.capitalize()} prime, signed factors, capacity and {len(words)} full words on {n} sites passed.")


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O for the certificate checks.")
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--prime", choices=tuple(CASES), default="first")
    parser.add_argument("--workers", type=_plain_int, default=3, choices=range(1, 5))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls-only", action="store_true")
    mode.add_argument("--selection", type=Path, help="Verify saved selection bytes directly")
    args = parser.parse_args()
    controls(args.prime)
    _, _, _, cutoff, sizes, _, stride, _, _, _, digest = CASES[args.prime]
    if args.controls_only:
        return
    with TemporaryDirectory(prefix="rs-adjacent-") as tmp:
        root = Path(tmp)
        source = Path(__file__).with_suffix(".cpp")
        program = root / "census"
        flags = ["-DSECOND_PRIME"] if args.prime == "second" else []
        run(["c++", *flags, "-std=c++20", "-O3", "-pthread", "-Wall", "-Wextra", "-Werror",
             str(source), "-o", str(program)], check=True)
        for a in (0, 1):
            write_pool(root / f"pool{a}.dat", a, cutoff, sizes)
        mode = "replay" if args.selection else "build"
        selection = args.selection or root / "choice.bin"
        run([str(program), str(root / "pool"), str(args.workers), mode, str(selection)], check=True)
        assert selection.stat().st_size == 3 * stride
        assert sha256(selection.read_bytes()).hexdigest() == digest
        print("Selection digest and both capacity constraints passed.")


if __name__ == "__main__":
    main()
