"""Exact cubic list counts on the two named primes, with small lift controls."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: named_cubic.py")


from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

if __package__:
    from . import new_quotient as a
else:
    import new_quotient as a

P = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
)
n = 1 << 30


def phase_count(N, u, t):
    @cache
    def weight(j):
        return 0 if j % 2 else (j + sum(weight(c) for c in a.children(j, N))) % N

    @cache
    def rec(j, u):
        if u < 0:
            return {}
        if j % 2:
            return {(u, 0): 1} if u in (0, 1) else {}
        out = defaultdict(int)
        left, right = a.children(j, N)
        for bit in (0, 1):
            A = rec(left, u - bit)
            B = rec(right, u - bit)
            shift = bit * weight(j)
            for (s, x), v in A.items():
                for (r, y), w in B.items():
                    if s + r + bit <= t:
                        out[s + r + bit, (x + y + shift) % N] += v * w
        return dict(out)

    dist = {s: c for (size, s), c in rec(N // 2, u).items() if size == t}
    assert sum(dist.values()) == a.count(N.bit_length() - 1, u, t)
    assert all(s % 2 == 0 for s in dist)
    return dist


def unrank(N, depth, u, t, j, rank):
    if depth == 0:
        assert rank == 0 and u == 0 and t == 0
        return set()
    left, right = a.children(j, N)
    for bit in (0, 1):
        for s in range(t + 1 - bit):
            ca = a.count(depth - 1, u - bit, s)
            cb = a.count(depth - 1, u - bit, t - bit - s)
            if rank >= ca * cb:
                rank -= ca * cb
                continue
            return (
                ({j} if bit else set())
                | unrank(N, depth - 1, u - bit, s, left, rank // cb)
                | unrank(N, depth - 1, u - bit, t - bit - s, right, rank % cb)
            )
    raise AssertionError("rank outside family")


def divide(poly, p):
    # D=Y^4-Y, coefficient order increasing.
    work = poly[:]
    q = [0] * max(0, len(work) - 4)
    for i in range(len(work) - 1, 3, -1):
        c = work[i] % p
        q[i - 4] = c
        work[i] = 0
        work[i - 3] = (work[i - 3] + c) % p
    assert all(c % p == 0 for c in work)
    return q


def check(rate, N, u, p):
    t = N // rate + 4
    d = N.bit_length() - 1
    group = defaultdict(list)
    for rank in range(N // 2 + 1):
        nodes = unrank(N, d, u, t, N // 2, rank)
        sig = a.signature(nodes, N)
        group[sig].append(nodes)
    nodes = max(group.values(), key=len)
    assert len(nodes) >= 2
    h = 2
    n = N * h
    k = n // rate
    gen = a.root(p, n)
    z = gen * gen % p
    locators = [a.locator(T, z, p) for T in nodes]
    ref = locators[0]
    words = set()
    for L in locators:
        q = divide([(x - y) % p for x, y in zip(ref, L)], p)
        while q and q[-1] == 0:
            q.pop()
        assert not q or 2 * (len(q) - 1) + 1 < k
        hits = 0
        for i in range(n):
            x = pow(gen, i, p)
            y = x * x % p
            D = (y**4 - y) % p
            center = ((x - 1) * a.evaluate(ref, y, p) * pow(D, -1, p)) % p if D else 0
            msg = (x - 1) * a.evaluate(q, y, p) % p
            hits += center == msg
        assert hits >= (t + 1) * h - 1
        words.add(tuple(q))
    assert len(words) == len(nodes)
    print(
        "LIFT",
        rate,
        N,
        p,
        "sample_words",
        len(words),
        "min_guaranteed_hits",
        (t + 1) * h - 1,
        "checked_sites",
        n,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert tuple(p // 2**128 for p in P) == (2**30, 2**31)
    for rate, N, u, size, cap in (
        (2, 128, 4, 412422813098, 494927873),
        (4, 128, 2, 1257354914, 763363329),
        (8, 256, 2, 312184695811, 918552577),
    ):
        t = N // rate + 4
        C = a.count(N.bit_length() - 1, u, t)
        lower = (C + N // 2 - 1) // (N // 2)
        error = n - (t + 1) * (n // N) + 1
        assert (lower, error) == (size, cap)
        assert lower > (P[0 if rate == 4 else 1] // 2**128)
        print("COUNT", rate, N, u, t, C, lower, error, flush=True)
        for p in P:
            z = a.root(p, N)
            a.test_identities(N, p, z)
            nodes = a.witness(N, N.bit_length() - 1, u, t, N // 2)
            sig = a.signature(nodes, N)
            a.test_label(nodes, N, z, p, *sig)
            assert pow(z, N // 2, p) == p - 1
            check(rate, N, u, p)

    brute = Counter()
    for T in combinations(range(1, 16), 8):
        sig = a.signature(set(T), 16)
        if sig and sig[0] == 2:
            brute[sig[1]] += 1
    assert dict(brute) == phase_count(16, 2, 8)
    print("6435 eight-subsets checked")
    maxima = [max(phase_count(128, u, 36).values(), default=0) for u in range(8)]
    assert maxima == [0, 174018102, 1257484486, 861689415, 83754016, 500, 0, 0]
    assert max(maxima) < P[1] // 2**128
    print("Quarter-rate phase maxima", maxima)
