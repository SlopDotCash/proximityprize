"""Exact joint-list to scalar conversion in PairExcess.lean."""

import argparse
from collections import defaultdict
from itertools import product
from math import isqrt

from replay_pinned_list_floors import N, P_BLS, ROWS

BLS_CAP = P_BLS // 2**128


def root_cap(n, t, a, groups, size):
    """Largest nonnegative M satisfying the quadratic in the Lean proof."""
    gap = t * t - n * a
    price = n * (t - a)
    assert 0 <= a < t <= n and gap > 0
    excess = price * groups * size**2
    r = (price + isqrt(price**2 + 4 * gap * excess)) // (2 * gap)
    assert gap * r**2 <= price * r + excess
    assert gap * (r + 1)**2 > price * (r + 1) + excess
    return r


def pinned():
    """The same list cap for all rates and a refined split for RS."""
    for row in ROWS:
        k, A = row["k"], row["A"]
        assert row["budget"] <= BLS_CAP < 2**127
        a = A - 1
        t = isqrt(N * a) + 1
        e = N - t
        raw = root_cap(N, t, a, BLS_CAP, e + 1)
        assert raw < 2**108
        # Remove lines with >= j joint sites first. On the others, the
        # private hits of each label force m or fewer labels per line.
        best = None
        for m in range(2, 17):
            j = t - e // m
            if j <= A or j**2 <= N * (k - 1):
                continue
            assert e < m * (t - j + 1)
            rich = N * (j - k + 1) // (j**2 - N * (k - 1))
            refined = (e + 1) * rich + root_cap(N, t, a, BLS_CAP, m)
            candidate = refined, m, j, rich
            if best is None or candidate < best:
                best = candidate
        assert best is not None and best[0] < raw
        print(f"1/{row['den']} | {A} | {e} | {raw} | {best[0]} | "
              f"{best[1]} | {best[2]} | {best[3]}")


def check_small():
    """Exhaust ordered pairs over F_5, length five, dimension three.

    Subtract codewords making the first three coordinates zero, then retain
    every message and label. Test jointness on each full hit set.
    """
    p, n, k, t, A = 5, 5, 3, 4, 3
    code = [tuple((a + b*x + c*x*x) % p for x in range(n))
            for a, b, c in product(range(p), repeat=k)]
    words = [(0, 0, 0, i, j) for i, j in product(range(p), repeat=2)]
    close = {u: [(f, {i for i in range(n) if f[i] == u[i]}) for f in code]
             for u in words}
    pairs = nontrivial = extra = 0
    for u, v in product(words, repeat=2):
        joint = {(f, g): S & T for f, S in close[u] for g, T in close[v]
                 if len(S & T) >= A}
        hits = {}
        groups = defaultdict(set)
        for x in range(p):
            word = tuple((a + x*b) % p for a, b in zip(u, v))
            for w, H in close[word]:
                if len(H) < t or any(H <= J for J in joint.values()):
                    continue
                hits[x] = set(sorted(H)[:t])
                for f, g in joint:
                    if all(w[i] == (f[i] + x*g[i]) % p for i in range(n)):
                        groups[f, g].add(x)
                break
        assert all(len(P) <= n - t + 1 for P in groups.values())
        for x, y in product(hits, repeat=2):
            if x != y and len(hits[x] & hits[y]) >= A:
                assert any({x, y} <= P for P in groups.values())
                extra += 1
        assert len(hits) <= root_cap(n, t, A - 1, len(joint), n - t + 1)
        pairs += 1
        nontrivial += len(hits) > 1
    print(f"Normalized pairs {pairs}, multiple labels {nontrivial}, covered pairs {extra}")
    assert pairs == 625 and nontrivial and extra


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("rate | A | errors | raw | refined | m | j | rich")
    pinned()
    check_small()
