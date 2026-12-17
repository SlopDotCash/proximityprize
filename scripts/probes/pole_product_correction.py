#!/usr/bin/env python3
"""Exact local reciprocal-pole mergers and their second-order correction.

This checks a finite block census and physical words in the named fields.
It does not claim a new production list endpoint from the mergers.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import resource
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from reciprocal_pole_eighth import children, expansion, PRIMES, certify, locator, evaluate, quotient

DEPTH = 7
MOD = 128


@cache
def cuts(depth):
    """All antichains with exactly one selected node on each leaf path."""
    if depth == 1:
        return (1,)
    shift = 1 << (depth - 1)
    return (1,) + tuple((a << 1) | (b << shift) for a, b in product(cuts(depth - 1), repeat=2))


@cache
def describe(depth, A, B):
    a, b = A & 1, B & 1
    if depth == 1:
        return a + b, 0, 0, (a - b,)
    shift = 1 << (depth - 1)
    mask = (1 << (shift - 1)) - 1
    x, c, e, s = describe(depth - 1, (A >> 1) & mask, (B >> 1) & mask)
    y, d, f, t = describe(depth - 1, A >> shift, B >> shift)
    weight = 1 << (depth - 2) if depth % 2 == 0 else MOD // 2
    scale = (1 << (DEPTH + 2 - depth)) - 1
    phase = ((a - b) * weight - e + scale * f) % MOD
    return a + b, c + d + abs(x - y), phase, tuple(-2 * z + (a - b) for z in s + t)


@cache
def node_list(j):
    return (j,) if j % 2 else (j,) + sum((node_list(k) for k in children(j, 256)), ())


def support(A, B, j):
    return frozenset(
        x
        for i, z in enumerate(node_list(j))
        for x in ((z,) if A >> i & 1 else ()) + ((-z % 256,) if B >> i & 1 else ())
    )


def direct_signature(depth, A, B):
    """Independent root-to-leaf weighted path sums, without the recurrence."""
    out = []

    def walk(level, offset, value, weight):
        value += weight * (((A >> offset) & 1) - ((B >> offset) & 1))
        if level == 1:
            out.append(value)
            return
        walk(level - 1, offset + 1, value, -2 * weight)
        walk(level - 1, offset + (1 << (level - 1)), value, -2 * weight)

    walk(depth, 0, 0, 1)
    return tuple(out)


def census():
    checks = 0
    for depth in (3, 4):
        for A, B in product((0,) + cuts(depth), repeat=2):
            assert describe(depth, A, B)[3] == direct_signature(depth, A, B)
            checks += 1
    classes = defaultdict(dict)
    raw = set()
    for A, B in product((0,) + cuts(5), repeat=2):
        _, cost, e, sig = describe(5, A, B)
        pattern = A & ~B, B & ~A
        classes[sig, e].setdefault(pattern, (A, B, cost))
        raw.add(pattern)
    sizes = Counter(len(row) for row in classes.values())
    assert len(raw) == 117627 and len(classes) == 117115
    assert sizes == {1: 116603, 2: 512}
    assert len((0,) + cuts(5)) ** 2 == 459684
    print(
        "path-signature controls",
        checks,
        "block supports",
        459684,
        "raw patterns",
        len(raw),
        "phase-preserving classes",
        len(classes),
        "merged pairs",
        sizes[2],
        flush=True,
    )
    return [tuple(row.values()) for row in classes.values() if len(row) > 1]


def derivative(P):
    return [(i * P[i]) for i in range(1, len(P))] or [0]


def field_checks(aliases):
    example = None
    for left, right in aliases:
        A, B, _ = left
        C, D, _ = right
        if A.bit_count() + B.bit_count() == C.bit_count() + D.bit_count() == 16:
            example = (A, B, C, D)
            break
    assert example is not None
    for p, gen in zip(PRIMES, (3, 37), strict=True):
        assert certify(p) == gen
        root = pow(gen, (p - 1) // 2**30, p)
        assert pow(root, 2**29, p) == p - 1
        zeta = pow(root, 2**22, p)
        zz = [pow(zeta, j, p) for j in range(256)]
        cayley = [0] + [(1 + x) * pow(1 - x, -1, p) % p for x in zz[1:]]
        for j in node_list(64):
            if j % 2 == 0:
                l, r = children(j, 256)
                assert (cayley[l] + cayley[r] + 2 * cayley[j]) % p == 0
                assert cayley[l] * cayley[r] % p == 1
                assert (cayley[l] ** 2 + cayley[r] ** 2 - 2 - 4 * (cayley[j] ** 2 - 1)) % p == 0
        for left, right in aliases:
            A, B, _ = left
            C, D, _ = right
            S, T = support(A, B, 16), support(C, D, 16)
            phaseS = sum(expansion(j) for j in S) % 256
            phaseT = sum(expansion(j) for j in T) % 256
            assert phaseS == phaseT
            assert sum(cayley[j] for j in S) % p == sum(cayley[j] for j in T) % p
        # Exact second jets of every nonidentity 256th-root parameter.
        for j in zz[1:]:
            F = [j * j % p, -j % p, -j % p, 1]
            G = [j % p, -j * j % p, 0, 0, p - 1, j]
            f0, f1, f2 = (
                evaluate(F, 1, p),
                evaluate(derivative(F), 1, p),
                evaluate(derivative(derivative(F)), 1, p),
            )
            g0, g1, g2 = (
                evaluate(G, 1, p),
                evaluate(derivative(G), 1, p),
                evaluate(derivative(derivative(G)), 1, p),
            )
            assert (g0 + f0) % p == (g1 + f1 + f0) % p == 0
            assert (g2 + f2 + 2 * f1) % p == 12 * j % p != 0
        # Embed one local merger into two full 36-site quotient supports.
        A, B, C, D = example
        S, T = support(A, B, 16), support(C, D, 16)
        for j, size in ((80, 3), (208, 3), (144, 4)):
            E = next(a for a in cuts(5) if a.bit_count() == size)
            U = support(E, E, j)
            S |= U
            T |= U
        assert len(S) == len(T) == 36 and S != T and not ({0, 64, 128, 192} & (S | T))
        phase = sum(expansion(j) for j in S) % 256
        assert phase == sum(expansion(j) for j in T) % 256
        z = pow(zeta, phase, p)
        R = [0] * 37
        R[36] = 1
        R[3] = -(1 + z * z) % p
        R[2] = R[1] = z
        R[0] = z * z % p
        den = [0, p - 1, 0, 0, 1]
        qs = []
        jets = []
        for U in (S, T):
            L = locator((zz[j] for j in sorted(U)), p)
            l0 = evaluate(L, 1, p)
            l1 = evaluate(derivative(L), 1, p)
            l2 = evaluate(derivative(derivative(L)), 1, p)
            first = sum(cayley[j] for j in U) % p
            second = sum(cayley[j] ** 2 - 1 for j in U) % p
            assert (4 * l2 - l0 * ((36 + first) ** 2 - 72 - 2 * first - second)) % p == 0
            jets.append((l0, l1, l2))
            Q = quotient(R, L, p)
            assert len(Q) <= 32
            assert all(
                (evaluate(R, y, p) - evaluate(L, y, p) - evaluate(den, y, p) * evaluate(Q, y, p))
                % p
                == 0
                for y in zz
            )
            qs.append(Q)
        assert jets[0][:2] == jets[1][:2]
        defect = (jets[0][2] - jets[1][2]) % p
        assert (
            defect
            == (
                {
                    3: 208495690616734370191225727620972970950678967889,
                    37: 127279292163244236346571433567755682669074977835,
                }[gen]
            )
        )
        assert defect != 0
        print("same-degree second-derivative defect", gen, defect, flush=True)
        assert qs[0] != qs[1] and evaluate(qs[0], 1, p) == evaluate(qs[1], 1, p)
        n, h = 8192, 32
        gamma = pow(root, 2**30 // n, p)
        grid = [pow(gamma, i, p) for i in range(n)]
        H = locator((grid[64 + 256 * i] for i in range(h - 1)), p)
        hv = [evaluate(H, x, p) for x in grid]
        center = []
        for i, x in enumerate(grid):
            y = zz[i % 256]
            if hv[i] == 0:
                val = 0
            elif i % 256 == 0:
                val = hv[i] * evaluate(qs[0], 1, p) % p
            else:
                val = hv[i] * evaluate(R, y, p) * pow(evaluate(den, y, p), -1, p) % p
            center.append(val)
        for Q in qs:
            qv = [evaluate(Q, y, p) for y in zz]
            hits = sum(center[i] == hv[i] * qv[i % 256] % p for i in range(n))
            assert hits >= 38 * h - 1
            expanded = [0] * (32 * h)
            for j, q in enumerate(Q):
                for i, a in enumerate(H):
                    expanded[j * h + i] = q * a % p
            for i in range(0, n, 512):
                assert evaluate(expanded, grid[i], p) == hv[i] * qv[i % 256] % p
        print(
            "named field",
            gen,
            "merged pairs",
            len(aliases),
            "second jets",
            255,
            "physical messages",
            2,
            "sites",
            n,
            "phase",
            phase,
            flush=True,
        )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    field_checks(census())


if __name__ == "__main__":
    main()
