#!/usr/bin/env python3
"""Bound within-phase projection sizes using relaxed triples.

Run with uv run --python 3.12 --with python-flint python <this script>.
See mca-phase-collisions.md. Requires a C++17 compiler.
"""

import subprocess
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_mca_phase_collisions import BLS, M, Q, V, automaton, primes, require


def tuples(d):
    return list(product((0, 1), repeat=d))


def differences(xs):
    return tuple(xs[0] - x for x in xs[1:])


def transitions(d):
    """For each carry and inactivity vector, find both child menus."""
    qs = sorted({differences(x) for x in tuples(d)})
    steps = []
    for i, q in enumerate(qs):
        for b in tuples(d):
            children = [[], []]
            for choices in product(*[(0,) if e else (-1, 1) for e in b]):
                delta = differences(choices)
                for h, sign in enumerate((1, -1)):
                    val = tuple(x + sign * a for x, a in zip(delta, q))
                    if all(x % 2 == 0 for x in val):
                        child = tuple(x // 2 for x in val)
                        if child in qs:
                            children[h].append(qs.index(child))
            if all(children):
                mask = sum(e << j for j, e in enumerate(b))
                steps.append((i, mask, *children))
    return qs, steps, qs.index((0,) * (d - 1))


def frequencies(d, shifted):
    """The first row is distinguished. The other two can be exchanged."""
    used = set()
    for f in product(range(128), repeat=d - 1):
        if f not in used:
            orbit = {
                tuple(g * x % 128 for x in perm)
                for perm in (f, f[::-1])
                for g in range(1, 128, 2)
                if not shifted or g % 8 == 1
            }
            used.update(orbit)
            yield len(orbit), f


def root_choices(d, shifted, side, qs):
    """Enumerate the root sign and its two children for all copies."""
    top = [
        (s, x, y)
        for s in ((-1, 1) if shifted else (-1,))
        for x, y in [(0, 0), *product((-1, 1), repeat=2)]
        if not shifted or (x, y)[side - 1] <= 0
    ]
    for cfg in product(top, repeat=d):
        s, x, y = zip(*cfg)
        q = tuple(a // 2 for a in differences(s))
        left = tuple(a + v for a, v in zip(differences(x), q))
        right = tuple(a - v for a, v in zip(differences(y), q))
        if any(a % 2 for a in left + right):
            continue
        l, r = tuple(a // 2 for a in left), tuple(a // 2 for a in right)
        if l in qs and r in qs:
            mask = sum((j == 0) << i for i, j in enumerate(x))
            yield s, x, y, qs.index(l), qs.index(r), mask, qs.index(q)


def tables(shifted):
    lines = []
    for table in automaton(6, 65, shifted):
        edges = [(x, y, s, d) for (x, y), row in table.items() for d, s in enumerate(row) if s >= 0]
        n = 1 + max(s for x, y, s, d in edges)
        lines.append(f"{n} {len(edges)}")
        lines.extend(" ".join(map(str, e)) for e in edges)
    return lines


def moment(binary, d, shifted, stages, v):
    qs, steps, start = transitions(d)
    freqs = list(frequencies(d, shifted))
    require(sum(n for n, f in freqs) == 128 ** (d - 1), "orbits")
    lines = stages + [f"{len(qs)} {start} {2 ** (d - 1)} {len(steps)} {len(freqs)}"]
    for i, b, l, r in steps:
        lines.append(" ".join(map(str, [i, b, len(l), *l, len(r), *r])))
    for n, f in freqs:
        exps = [sum(x * y for x, y in zip(f, q)) % 256 for q in qs]
        lines.append(" ".join(map(str, [n, *exps])))
    top = Counter((l, r, b, q) for _, _, _, l, r, b, q in root_choices(d, shifted, 1, qs))
    lines.append(str(len(top)))
    lines.extend(" ".join(map(str, [*k, a])) for k, a in top.items())
    bound = v * 2 ** (31 * (d - 1))
    moduli = list(primes(bound))
    lines.extend(f"{p} {z}" for p, z in moduli)
    proc = subprocess.run(
        [binary], input="\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE, check=True
    )
    count, modulus, scale = 0, 1, 256 ** (d - 1)
    for (p, _), line in zip(moduli, proc.stdout.splitlines(), strict=True):
        prime, x = map(int, line.split())
        require(p == prime, "output order")
        count += modulus * ((x - count * scale) * pow(scale * modulus, -1, p) % p)
        modulus *= p
    require(count <= bound < modulus, "CRT range")
    print(f"Moment {d}, {len(freqs)} frequencies, {count}")
    return count


def fourier_bound(d, shifted):
    """Relax every row to path and total parity after bounding free signs."""
    qs, steps, start = transitions(d)
    scale = 8192
    menus = []
    for i, b, l, r in steps:
        u, v = Counter(l), Counter(r)
        require(max(*u.values(), *v.values()) <= 2, "edge multiplicity")
        menus.append((i, b, u, v))
    tops = [(side, list(root_choices(d, shifted, side, qs))) for side in (1, 2)]

    def majorant(a, b, signs):
        w = []
        for j in range(128):
            r = (a * j + 128 * b) % 256
            w.append(16384 - min(r, 256 - r) ** 2)
        parity = [(-1) ** ((signs & z).bit_count()) for z in range(2**d)]

        def visit(j):
            out = [[0] * 2**d for _ in qs]
            if j % 2:
                out[start][0] = 1
                return out
            l, r = j // 2, 128 - j // 2
            left, right = visit(l), visit(r)
            for i, z, u, v in menus:
                for t in range(2**d):
                    x = sum((w[l] if k == 2 else scale) * left[s][t ^ z] for s, k in u.items())
                    y = sum((w[r] if k == 2 else scale) * right[s][t ^ z] for s, k in v.items())
                    out[i][t] += x * y * parity[z]
            return out

        left, right = visit(32), visit(96)
        total = 0
        for side, entries in tops:
            for s, x, y, l, r, z, _ in entries:
                weight = 1
                for coord, j, free in (
                    (s, 64, shifted),
                    (x, 32, not shifted or side == 2),
                    (y, 96, not shifted or side == 1),
                ):
                    if free and len(set(coord)) == 1 and coord[0] != 0:
                        # Use the two common choices once, at the positive sign.
                        weight *= w[j] if coord[0] == 1 else 0
                    else:
                        weight *= scale
                total += left[l][z] * right[r][z] * weight * parity[z]
        return total

    error = 0
    for a in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        for b in (0, 1):
            if a or b:
                value = sum(majorant(a, b, z) for z in range(2**d))
                require(value >= 0, "negative majorant")
                error += value * (1 if a == 0 else 128 // a)
    # Average over signs and the two (symmetric) poles.
    return error // (scale**127 * 2 ** (d + 1)) + 1


def compute(binary, shifted):
    if shifted:
        v, q = 23131440265375767057820509590683571008, 23232242296915428592444321248512446312
        g = 2453
    else:
        v, q, g = V, Q, 2291
    stages = tables(shifted)
    print(f"Shifted padding {shifted}")
    a, b, c = (moment(binary, d, shifted, stages, v) for d in (1, 2, 3))
    triple = c - 3 * b + 2 * a
    require(a == v and b >= q and triple >= 0 and triple % 2 == 0, "distinct triples")
    e, f, h = (fourier_bound(d, shifted) for d in (1, 2, 3))
    print(f"Distinct triple bound {triple}, character errors {e}, {f}, {h}")
    cap = (9 * (v + e) - 3 * (q - f) + triple + h) // (6 * 512)
    lower = (3 * (v - e) - q - f + 1023) // 1024
    print(f"Every phase, each pole has between {lower} and {cap} values")
    if shifted:
        require(cap <= 45083227533264090948046736858154119, "shifted cap")
    else:
        require(2 * cap <= 84196868343832574268787467380597835, "ordinary cap")
    w, r = divmod(M, g)
    lines = 2003302677179528193446423423
    require(r < g - 1 and (cap - 2**111) * (g - 2) > 4 * g * M * lines, "monotonicity")
    labels = 1 + 2 * w * cap + 4 * r * r * lines // (g - 2)
    require(labels <= BLS // 2**128, "mixed upper bound")
    groups = M // (g - 1)
    require(2 * groups * lower > BLS // 2**128 and 2 * groups * (2 * cap) ** 2 < BLS, "attack")
    print(f"At g={g} the restricted count is at most {labels}")


if __name__ == "__main__":
    for g in range(1, 256, 2):

        def parity(j, g=g):
            return ((g - 1) // 2 + g * j // 256) % 2

        for j in range(2, 128, 2):
            require(parity(j) == parity(j // 2) ^ parity(128 - j // 2), "weight parity")
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "triples"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", Path(__file__).with_suffix(".cpp"), "-o", binary],
            check=True,
        )
        compute(binary, False)
        compute(binary, True)
