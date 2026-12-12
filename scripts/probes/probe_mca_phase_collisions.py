#!/usr/bin/env python3
"""Exact phase-sensitive count for the two derivative projections.

Run with uv run --python 3.12 --with python-flint python <this script>.
Requires a C++17 compiler. Everything including the Fourier transform is integral.
"""

import subprocess
from collections import Counter
from itertools import product
from math import comb, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_mca_rigid_projections import BLS, occupancy, require

V = 21600716276571514192830512895918748608
Q = 21697359080157802575958322038765069872
M = 2**22


def automaton(height, target, shifted):
    """One state per attainable set of (path deviation, total occupancy)."""
    states = [((0, 0),)]
    levels = []
    for h in range(1, height + 1):
        indices = {}
        transitions = {}
        for i, left in enumerate(states):
            for j, right in enumerate(states[: i + 1]):
                common = [(t, r + s) for t, r in left for u, s in right if t == u]
                row = []
                for devs in ((-1, 1), (0,)):
                    if shifted and h == height and devs == (-1, 1):
                        devs = (-1,)
                    joined = frozenset(
                        (t + d, r + 1 + d)
                        for t, r in common
                        for d in devs
                        if abs(t + d) <= height - h
                    )
                    if h == height:
                        row.append(0 if (0, target) in joined else -1)
                    else:
                        row.append(indices.setdefault(joined, len(indices)) if joined else -1)
                transitions[i, j] = transitions[j, i] = tuple(row)
        levels.append((len(states), transitions))
        states = list(indices)

    # Identify two child states exactly when every other child and every
    # parent activity give the same (already compressed) output class.
    compressed = []
    classes = {-1: -1, 0: 0}
    for n, transitions in reversed(levels):
        keys = {}
        new = {-1: -1}
        for i in range(n):
            signature = tuple(classes[k] for j in range(n) for k in transitions[i, j])
            new[i] = keys.setdefault(signature, len(keys)) if max(signature) >= 0 else -1
        stage = {}
        for (i, j), row in transitions.items():
            x, y = new[i], new[j]
            v = tuple(classes[k] for k in row)
            if min(x, y) >= 0:
                require(stage.setdefault((x, y), v) == v, "invalid identification")
            else:
                require(max(v) < 0, "lost a transition")
        compressed.append(stage)
        classes = new
    return compressed[::-1]


def tables(height, target, shifted):
    lines = [str(height)]
    counts = [1]
    sizes = []
    for h, table in enumerate(automaton(height, target, shifted), start=1):
        n = len(counts)
        sizes.append(n)
        r = 1 + max(max(row) for row in table.values())
        out = [0] * r
        edges = [(d, s, x, y) for (x, y), row in table.items() for d, s in enumerate(row) if s >= 0]
        lines.append(f"{n} {r} {len(edges)}")
        for d, s, x, y in edges:
            lines.append(f"{d} {s} {x} {y}")
            weight = 4 if d else (2 if shifted and h == height else 1)
            out[s] += weight * counts[x] * counts[y]
        counts = out
    print(f"Height {height}, target {target}, shifted {shifted}, states {sizes}, V {counts[0]}")
    return lines, counts[0]


def primes(bound):
    """All transform roots have order 256."""
    modulus = 1
    for p in range(2**23 - 255, 2**22, -256):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        z = next(pow(j, (p - 1) // 256, p) for j in range(2, p) if pow(j, (p - 1) // 2, p) == p - 1)
        require(pow(z, 128, p) == p - 1, "transform order")
        yield p, z
        modulus *= p
        if modulus > bound:
            break


def root_terms(shifted):
    """Sum both pole projections. Interchanging children moves the restriction."""
    terms = Counter()
    for side in (1, 2):
        choices = [
            (r, x, y)
            for r in ((-1, 1) if shifted else (-1,))
            for x, y in [(0, 0), *product((-1, 1), repeat=2)]
            if not shifted or (x, y)[side - 1] <= 0
        ]
        for (s, x, y), (t, u, v) in product(choices, repeat=2):
            q = (s - t) // 2
            if (x - u + q) % 2 or (y - v - q) % 2:
                continue
            l, r = (x - u + q) // 2, (y - v - q) // 2
            if max(abs(l), abs(r)) <= 1:
                terms[abs(x), abs(u), l % 3, r % 3, q] += 1
    return [str(len(terms))] + [" ".join(map(str, (*key, n))) for key, n in terms.items()]


def collisions(binary, height, target, max_patterns, shifted=False):
    lines, count = tables(height, target, shifted)
    lines.extend(root_terms(shifted))
    # Each derivative has at most one orientation from each occupancy pattern.
    moduli = list(primes(2 * max_patterns * count))
    lines.extend(f"{p} {z}" for p, z in moduli)
    result = subprocess.run(
        [binary], input="\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE, check=True
    )
    total = same = 0
    modulus = 1
    for (p, z), line in zip(moduli, result.stdout.splitlines(), strict=True):
        prime, a, b = map(int, line.split())
        require(prime == p, "output order")
        total += modulus * ((a - total) * pow(modulus, -1, p) % p)
        same += modulus * ((b - 128 * same) * pow(128 * modulus, -1, p) % p)
        modulus *= p
    require(2 * count <= same <= total <= 2 * max_patterns * count < modulus, "CRT range")
    require(total % 2 == same % 2 == 0, "pole symmetry")
    print(f"Moduli {len(moduli)}, all pairs {total // 2}, phase-preserving pairs {same // 2}")
    return count, total // 2, same // 2


def direct(target, shifted=False):
    """Enumerate all masks for the order-32 control, deduplicating orientations."""
    z = pow(7, (BLS - 1) // 256, BLS)
    grid = {e: pow(z, e, BLS) for e in range(-120, 121, 8)}
    cot = {x: (1 + x) * pow(1 - x, -1, BLS) % BLS for x in grid.values() if x != 1}
    choices = [(0, 0, 0), (2, 0, 0)] + [(1, x, y) for x, y in product((-1, 1), repeat=2)]
    signatures = {}
    patterns = set()
    for blocks in product(choices, repeat=7):
        c = [0] + [t[0] for t in blocks]
        if sum(c) != target or any(
            c[4] + c[2 if j in (1, 7) else 6] + c[j] != 3 for j in (1, 3, 5, 7)
        ):
            continue
        patterns.add(tuple(c))
        exps = []
        for j, (occ, a, b) in enumerate(blocks, 1):
            if occ == 1:
                exps.extend([8 * j * a, 8 * (16 - j) * b])
            elif occ == 2:
                exps.extend([8 * j, -8 * j, 128 - 8 * j, 8 * j - 128])
        if shifted and 32 in exps:
            continue
        for root in (-64, 64) if shifted else (-64,):
            roots = [grid[e] for e in [root] + exps]
            p = tuple(prod(y - x for x in roots) % BLS for y in (0, 1, -1))
            amp = sum(cot[x] for x in roots) % BLS
            key = (root, tuple(t[1:] for t in blocks))
            require(signatures.setdefault(key, (amp, p)) == (amp, p), "phase mismatch")
    all_pairs = sum(v * v for v in Counter(a for a, p in signatures.values()).values())
    same = sum(v * v for v in Counter(signatures.values()).values())
    return len(patterns), (len(signatures), all_pairs, same)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "collisions"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", Path(__file__).with_suffix(".cpp"), "-o", binary],
            check=True,
        )
        for target, shifted in product((7, 8, 9), (False, True)):
            patterns, actual = direct(target, shifted)
            require(
                collisions(binary, 3, target, patterns, shifted) == actual, "direct enumeration"
            )
        counts = {s: x for (r, s), x in occupancy(6, 6).items() if r == 65}
        require(sum(counts.values()) < 2**37, "occupancy count")
        require(
            collisions(binary, 6, 65, sum(counts.values()))
            == (V, 47231683966521691710885772291234217856, Q),
            "production count",
        )
        v, all_pairs, q = collisions(binary, 6, 65, sum(counts.values()), True)
        require(
            (v, all_pairs, q)
            == (
                23131440265375767057820509590683571008,
                49462735721237172132963394142570823608,
                23232242296915428592444321248512446312,
            ),
            "shifted count",
        )
        size = (3 * v - q + 511) // 512
        w = (BLS // 2**128) // size + 1
        require(w * size > BLS // 2**128 and 2 * w * size**2 < BLS, "translations")
        require((w, M // w, 124 * M + 1 - M // w) == (1710, 2452, 520091245), "BLS shifted")
        print(f"Combined count >= {size}, {w * size} labels at {124 * M + 1 - M // w:,} errors")
        for g, power in ((1101, 117), (809, 112)):
            groups = M // g
            loss = size - (2**128 - 1) // groups
            exceptions = 4 * comb(size, 2) // (128 * loss)
            require(0 < exceptions < 2**power and 2 * groups * size**2 < 2**254, "norm")
            require(groups * (size - loss + 1) >= 2**128, "budget")
            print(f"At most {exceptions} exceptional primes at {124 * M + 1 - g:,} errors")
