"""Exact BLS pole derivative certificate. Accept the compiled triangular checker as argument.

See docs/research/proximity-gap/mca-pole-derivative.md. Only the supplied
integer basis is taken as data. Membership, index, the integer matrix used
for enumeration and all mask counts are verified here.
"""

import json
import subprocess
import sys
from collections import Counter, defaultdict
from functools import cache
from math import isqrt
from pathlib import Path

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
M = 1 << 22
B = P >> 128
RANK = 64
SCALE = 1 << 18


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


D = ((0,), (-1, 1), (0,))


def states(cap, dual=False):
    """Each state is the set of possible (path excess, empty, full) triples."""
    layers = []
    current = {frozenset({(0, 0, 0)}): 1}
    for depth in range(6):
        top = dual and depth == 5
        following = Counter()
        transitions = defaultdict(list)
        for A, na in current.items():
            for B, nb in current.items():
                for single in (False, True):
                    exits = frozenset(
                        (h + e, i + k + (e < 0), j + l + (e > 0))
                        for h, i, j in A
                        for g, k, l in B
                        if h == g
                        for e in ((0,) if single else (-1, 1))
                        if not (top and e == 1)
                        if i + k + (e < 0) <= cap and j + l + (e > 0) <= cap + 2
                    )
                    if exits:
                        following[exits] += na * nb * ((2 if top else 4) if single else 1)
                        transitions[exits].append((A, B, single))
        layers.append(transitions)
        current = following
    accepted = [A for A in current if any(h == 0 and j == i + 2 for h, i, j in A)]
    total = 2 * sum(current[A] for A in accepted)
    return compress(layers, accepted, total, dual), [0], total


def compress(layers, accepted, total, dual):
    """Merge interchangeable states, then verify the entire transition table."""
    classes = {state: 0 for state in accepted}
    result = []
    for layer in reversed(layers):
        contexts = defaultdict(set)
        for parent, c in classes.items():
            for a, b, single in layer[parent]:
                contexts[a].add((b, single, c))
        ids = {}
        child = {a: ids.setdefault(frozenset(t), len(ids)) for a, t in contexts.items()}
        sizes = Counter(child.values())
        seen = Counter()
        transitions = defaultdict(list)
        for parent, c in classes.items():
            for a, b, single in layer[parent]:
                key = child[a], child[b], single
                seen[c, key] += 1
        for (c, key), count in seen.items():
            i, j, _ = key
            need(count == sizes[i] * sizes[j], "incomplete transition class")
            transitions[c].append(key)
        result.append(transitions)
        classes = child
    need(len(classes) == 1 and set(classes.values()) == {0}, "leaf")
    counts = {0: 1}
    for depth, layer in enumerate(reversed(result)):
        choices = 2 if dual and depth == 5 else 4
        counts = {
            c: sum(counts[a] * counts[b] * (choices if flag else 1) for a, b, flag in triples)
            for c, triples in layer.items()
        }
    need(2 * counts[0] == total, "compression changed count")
    return result[::-1]


@cache
def differences(a, b, restricted):
    return Counter(x - y for x in D[a] for y in D[b] if not restricted or (x != 1 and y != 1))


def collision_count(cap, dual=False):
    """Ordered pairs of feasible orientation vectors agreeing in phase and formal derivative."""
    layers, accepted, mass = states(cap, dual)

    def convolve(total, left, right):
        """Convolution on Z/256 x Z/2. Use a carry-free product for dense tables."""
        if len(left) * len(right) < 4096:
            for (x, y), n in left.items():
                for (a, b), m in right.items():
                    total[(x + a) % 256, y ^ b] += m * n
            return
        # Strictly below the top fork there are at most 31 blocks,
        # with five possible orientations at each block in each tree.
        need(5**62 < 2**160 - 1, "packing width")

        def pack(table):
            parts = [bytearray(20 * 256) for _ in range(2)]
            for (i, j), n in table.items():
                parts[j][20 * i : 20 * i + 20] = n.to_bytes(20, "little")
            return [int.from_bytes(v, "little") for v in parts]

        a, b = pack(left)
        c, d = pack(right)
        for j, v in enumerate((a * c + b * d, a * d + b * c)):
            raw = (v % ((1 << (160 * 256)) - 1)).to_bytes(20 * 256, "little")
            for i in range(256):
                n = int.from_bytes(raw[20 * i : 20 * i + 20], "little")
                if n:
                    total[i, j] += n

    @cache
    def node(j, w, r, s, A, B, restricted=False):
        out = Counter()
        for delta, mult in differences(r, s, restricted).items():
            if (w + delta) % 2:
                continue
            u = (w + delta) // 2
            if j % 2:
                if u == 0:
                    out[0, 0] += mult
                continue
            # These are the net contributions to J/2 and K/2 of a carry u.
            # Swapping words and reversing both sign strings preserves delta.
            # Reversing signs alone negates all carries.
            sub = below(j, abs(u), min(A, B), max(A, B))
            for (a, b), n in sub.items():
                residue = (a if u >= 0 else -a) + (64 + j // 2) * u
                out[residue % 256, (b + u) % 2] += mult * n
        return out

    @cache
    def below(j, w, A, B, ban=None):
        out = Counter()
        layer = layers[(j & -j).bit_length() - 2]
        for C, E, r in layer[A]:
            for F, G, s in layer[B]:
                if (w + r + s) % 2:
                    continue
                left = node(j // 2, w, r, s, C, F, ban == 32)
                if not left:
                    continue
                right = node(128 - j // 2, -w, r, s, E, G, ban == 96)
                if not right:
                    continue
                if j == 64:
                    # Only retain the pair of residues cancelling the root.
                    a, b = -96 * w % 256, w % 2
                    out[a, b] += sum(
                        n * right.get(((a - x) % 256, b ^ y), 0) for (x, y), n in left.items()
                    )
                else:
                    convolve(out, left, right)
        return out

    # Below the two top nodes all signs are free. Keep the signed root
    # carries here so that no sign symmetry is needed across a restriction.
    def energy(ban):
        return sum(
            mult * below(64, w, A, B, ban)[-96 * w % 256, w % 2]
            for A in accepted
            for B in accepted
            for w, mult in ((-1, 1), (0, 2), (1, 1))
        )

    pairs = energy(32 if dual else None)
    if dual:
        need(pairs == energy(96), "second pole")
    node.cache_clear()
    below.cache_clear()
    return mass, pairs


@cache
def below_cost(depth, e, h, c, weighted):
    """Size and rounded norm. Charge ceil(leaf coefficient squared / 256)."""
    if not 0 <= h - e <= 2 * depth:
        return {}
    if not depth:
        return {
            e: sum(1 << (128 * (((c + 64 * x) ** 2 + 255) // 256 if weighted else 0)) for x in D[e])
        }
    counts = Counter()
    for x in D[e]:
        incoming = abs(c + (1 << (6 - depth)) * x)
        for child in range(3):
            branch = below_cost(depth - 1, child, h - e, incoming, weighted)
            for i, v in branch.items():
                for j, w in branch.items():
                    if j >= i and i + j + e <= 131:
                        counts[i + j + e] += (1 if i == j else 2) * v * w
    return counts


def loss():
    mass = below_cost(6, 1, 7, 0, False)[131]
    packed = below_cost(6, 1, 7, 0, True)[131]
    digits = []
    while packed:
        packed, x = divmod(packed, 1 << 128)
        digits.append(x)
    # A carry strictly decreases the digit sum.
    need(sum(digits) == mass == 45676856203697653225156028504558348032, "bad norm count")
    tail = sum(digits[128 * 16 + 1 :])
    need(tail == 255556469576164972033678296527056, "bad tail")
    return tail


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def gram(rows):
    return [[dot(a, b) for b in rows] for a in rows]


def positive_minors(matrix):
    """Fraction-free elimination in the upper triangle. Keep all pivot rows."""
    last = 1
    for i, row in enumerate(matrix):
        pivot = row[i]
        need(pivot > 0, ("nonpositive minor", i))
        for j in range(i + 1, len(matrix)):
            for k in range(j, len(matrix)):
                q, r = divmod(pivot * matrix[j][k] - row[j] * row[k], last)
                need(not r, "inexact elimination")
                matrix[j][k] = q
        last = pivot
    return last


def member(j, v):
    if j % 2:
        return v[j // 2]
    a = member(j // 2, v)
    b = member(128 - j // 2, v)
    need((a + b) % (128 // (j & -j)) == 0, ("fork", j))
    return a


def triangular():
    z = pow(7, (P - 1) // 256, P)
    need(pow(z, 128, P) == P - 1, "root order")

    def cot(j):
        x = pow(z, j, P)
        return (1 + x) * pow(1 - x, -1, P) % P

    C = [cot(i) for i in range(1, 128, 2)]
    for j in range(2, 128, 2):
        need((cot(j // 2) - cot(128 - j // 2) - 2 * cot(j)) % P == 0, ("subdivision", j))
    basis = json.loads(
        Path(__file__).with_name("pole_derivative_basis.json").read_text(encoding="utf-8")
    )
    need(len(basis) == RANK, "rank")
    for v in basis:
        need(len(v) == RANK and all(type(x) is int for x in v), "basis row")
        member(64, v)
        need(dot(v, C) % P == 0, "kernel")
    G = gram(basis)
    A = [r.copy() for r in G]
    need(positive_minors(A) == (P * 2**321) ** 2, "kernel index")
    # Produce a contraction, then check it directly by Sylvester's criterion.
    U = [[0] * RANK for _ in range(RANK)]
    for i in range(RANK):
        prev = A[i - 1][i - 1] if i else 1
        for j in range(i, RANK):
            a = A[i][j]
            U[i][j] = (1 if a >= 0 else -1) * isqrt((a * (SCALE - 128)) ** 2 // (A[i][i] * prev))
    H = gram(list(zip(*U, strict=True)))
    positive_minors(
        [[SCALE**2 * g - h for g, h in zip(r, s, strict=True)] for r, s in zip(G, H, strict=True)]
    )
    return U


def check_kernel(executable):
    rows = triangular()
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    try:
        process = subprocess.run(
            [str(executable)], input=data, check=True, text=True, capture_output=True
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"compiled checker failed to run: {error}") from error
    need(process.stdout == "29748996\n", "unexpected enumeration count")
    print(
        "verified BLS kernel, determinant, contraction and",
        process.stdout.strip(),
        "nodes",
        flush=True,
    )


def prime_rows(lower):
    """A second conclusion for most primes. No use of the BLS lattice here."""

    def powers(j):
        row = [0] * 128
        for i in range(1, 128 // (j & -j)):
            q, r = divmod(i * j, 128)
            row[r] += (-1) ** q
        return row

    rows = [powers(j) for j in range(1, 128)]
    positive_minors(gram(rows[::2]))
    G = gram(rows)
    positive_minors(
        [[(500 if i == j else 0) - x for j, x in enumerate(row)] for i, row in enumerate(G)]
    )
    need((119 * 500) ** 64 < 2 ** (4 * 254), "norm bound")
    size = lower // 512
    for cap, gain in [(2**128, 1036), (2**128, 1035), (2**127, 2072)]:
        shifts = M // gain
        need(shifts * size > cap and (shifts - 1) * size**2 < 2**254, "prime shifts")
        exceptions = size * (size - 1) // (128 * (size - cap // shifts))
        need(exceptions < 2**123, "exception bound")
        print("budget", cap, "failure by", 124 * M + 1 - gain, "at most", exceptions, "exceptions")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 pole_derivative.py PATH_TO_COMPILED_CHECKER")
    # Refuse a missing, non-regular or non-executable checker with a
    # clean message instead of tracebacking in resolve(strict=True)
    # or in subprocess after the triangular basis is built.
    import os
    checker = Path(sys.argv[1])
    if not checker.is_file() or not os.access(checker, os.X_OK):
        raise SystemExit(f"compiled checker is not an executable file: {sys.argv[1]}")
    check_kernel(checker.resolve())
    tail = loss()
    print("rounded tail", tail, flush=True)
    n, e = collision_count(6)
    print("orientations", n, "ordered collisions", e, flush=True)
    need(
        n == 43156326767723319114320871306207166464 and e == 43382460675366503413305297578164748288,
        "pair count",
    )
    lower = (3 * n - e) // 2
    prime_rows(lower)
    first = (lower - tail + 511) // 512
    r = B // first + 1
    need(r * first > B and (r - 1) * first**2 < P and M // r == 2288, "single-pole packing")
    print("single-pole size", first, "shifts", r, "gain", M // r, flush=True)
    n, e = collision_count(7, dual=True)
    print("restricted orientations", n, "ordered collisions per pole", e, flush=True)
    need(
        n == 23125839625857636375866681264198123520 and e == 23224916803846013329711220740532994048,
        "restricted pair count",
    )
    lower = (3 * n - e) // 2
    size = (2 * (lower - tail) + 511) // 512
    shifts = B // size + 1
    gain = M // shifts
    need(
        shifts * size > B and (2 * shifts - 1) * size**2 < P and shifts * gain <= M, "shift packing"
    )
    need(gain == 2452, "target")
    print(
        "combined size in one phase",
        size,
        "shifts",
        shifts,
        "gain",
        gain,
        "failure by",
        124 * M + 1 - gain,
    )


if __name__ == "__main__":
    main()
