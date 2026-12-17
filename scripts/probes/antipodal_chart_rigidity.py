#!/usr/bin/env python3
"""Exact tests for two-chart rigidity and complete integer pole labels.

No production endpoint, field-moment injectivity, or finite-field converse is
claimed. All production counts below generously omit phase restrictions.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
from collections import Counter
from functools import cache
from itertools import product
import resource


@cache
def paired_counts(depth):
    """Independent count on the collapsed antipodal-pair tree."""
    if depth == 0:
        return {(0, 0): 1}
    child = paired_counts(depth - 1)
    out = Counter()
    for (u, s), m in child.items():
        for (v, t), n in child.items():
            if u == v:
                for bit in (0, 1):
                    out[u + bit, s + t + bit] += m * n
    return dict(out)


def joint_counts(depth):
    """Two original trees with independent root bits and both path constraints."""
    rows = Counter({(a, a, 0, a): 1 for a in (0, 1)})
    for _ in range(2, depth + 1):
        out = Counter()
        for (a, u, v, s), m in rows.items():
            for (b, w, z, t), n in rows.items():
                if u != w or v + b != z + a:
                    continue
                for c in (0, 1):
                    out[c, u + c, v + b, s + t + c] += m * n
        rows = out
    out = Counter()
    for (a, u, v, s), m in rows.items():
        for (b, w, z, t), n in rows.items():
            if u == w and v + b == z + a:
                out[u, v + b, s + t] += m * n
    return out


def direct_chart_controls():
    total = 0
    for N in (4, 8, 16):
        nodes = [j for j in range(1, N) if j != N // 2]
        paths = []
        for j in range(1, N, 2):
            path = []
            while j:
                path.append(j)
                j = -2 * j % N
            paths.append(path)
        direct = Counter()
        for mask in range(1 << len(nodes)):
            T = {j for i, j in enumerate(nodes) if mask >> i & 1}
            V = {(j + N // 2) % N for j in T}
            us = {sum(j in T for j in path) for path in paths}
            vs = {sum(j in V for j in path) for path in paths}
            if len(us) == len(vs) == 1:
                u, v = next(iter(us)), next(iter(vs))
                assert T == V and u == v and len(T) % 2 == 0
                direct[u, v, len(T)] += 1
            total += 1
        depth = N.bit_length() - 2
        paired = Counter({(u, u, 2 * s): m for (u, s), m in paired_counts(depth).items()})
        assert direct == paired == joint_counts(depth)
    print("exhaustive actual-root subsets", total, flush=True)


def production_counts():
    for N, rate in ((128, 2), (128, 4), (256, 8), (256, 16)):
        depth, cap = N.bit_length() - 2, N // rate + 7
        paired = paired_counts(depth)
        joint = joint_counts(depth)
        assert joint == Counter({(u, u, 2 * s): m for (u, s), m in paired.items()})
        total = sum(m for (u, s), m in paired.items() if 2 * s <= cap)
        exact = {u: m for (u, s), m in paired.items() if 2 * s == cap - 1}
        expected = {(128, 2): 32312108, (128, 4): 690542, (256, 8): 13370094, (256, 16): 14790}
        assert total == expected[N, rate] < 2**30
        print(
            "generous production census",
            N,
            rate,
            "max size",
            cap,
            "all targets and sizes",
            total,
            "at size",
            cap - 1,
            sorted(exact.items()),
            flush=True,
        )


def encoding(q, xs):
    return sum(x * q**i for i, x in enumerate(xs))


def digit_controls():
    cases = 0
    for n in range(9):
        words = list(product((0, 1), repeat=n))
        joint = {}
        for a, b in product(words, repeat=2):
            first = encoding(-2, a) - encoding(-2, b)
            second = encoding(4, tuple(x + y for x, y in zip(a, b)))
            label = first, second
            assert label not in joint
            joint[label] = a, b
            cases += 1
        assert len(joint) == 4**n
    # Boundary cases: either one of the two labels alone is insufficient.
    assert encoding(-2, (1, 0)) - encoding(-2, (1, 0)) == 0
    assert encoding(-2, (0, 1)) - encoding(-2, (0, 1)) == 0
    assert encoding(4, (2, 0)) != encoding(4, (0, 2))
    a, b, c, d = (1, 0), (0, 1), (0, 1), (1, 0)
    assert encoding(4, tuple(x + y for x, y in zip(a, b))) == encoding(
        4, tuple(x + y for x, y in zip(c, d))
    )
    assert encoding(-2, a) - encoding(-2, b) != encoding(-2, c) - encoding(-2, d)
    print("all binary-string pairs through length eight", cases, flush=True)


def physical_moment_controls():
    # Independent product differentiation at the actual named-prime roots.
    primes = (
        365375409332725729550921208179070755120141565953,
        730750818665451459101842416358141509841924915201,
    )
    for p, gen in zip(primes, (3, 37)):
        z = pow(gen, (p - 1) // 16, p)
        assert pow(z, 8, p) == p - 1
        roots = [pow(z, j, p) for j in range(1, 16)]
        cs = [(1 + r) * pow(1 - r, -1, p) % p for r in roots]
        for mask in range(1 << 15):
            l0, l1, l2, m, S, U = 1, 0, 0, 0, 0, 0
            for i, (r, c) in enumerate(zip(roots, cs)):
                if mask >> i & 1:
                    f = (1 - r) % p
                    l0, l1, l2 = l0 * f % p, (l1 * f + l0) % p, (l2 * f + 2 * l1) % p
                    m += 1
                    S += c
                    U += c * c - 1
            assert (2 * l1 - l0 * (m + S)) % p == 0
            assert (4 * l2 - l0 * ((m + S) ** 2 - 2 * m - 2 * S - U)) % p == 0
        print("named-field first and second jets", gen, "all supports", 1 << 15, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    direct_chart_controls()
    production_counts()
    digit_controls()
    physical_moment_controls()


if __name__ == "__main__":
    main()
