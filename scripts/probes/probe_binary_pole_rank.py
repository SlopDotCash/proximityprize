"""Exact checks for binary-pole-rank.md. Use --private for the BLS-only test."""

import argparse
from math import prod

N = 2**30
H = N // 256
A = 549453955
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def binary():
    assert 130 * H + H - 1 + 132 == A and 2 * 132 < H
    counts = [1] + [0] * 255
    for w in range(1, 125):
        counts = [v + counts[i - w] for i, v in enumerate(counts)]
    size = counts[33]
    assert sum(counts) == 2**124
    assert size == max(counts) == 2**116 + 1024 < P >> 128
    print("binary population", size)
    negative = {4, 5, 6, 10, 20, 40, 80, 124}
    assert sum(negative) % 256 == 33
    sums = {0}
    for w in range(1, 125):
        delta = -w if w in negative else w
        assert w <= 3 or -delta in sums
        sums |= {s + delta for s in sums}
    print("triangular minor", 124 - 3 + 1)
    spare = [1, 2, 4, 8, 16, 32, 64, 124, 7]
    sums = {0}
    for w in spare:
        sums |= {(s + w) % 256 for s in sums}
    assert len(set(spare)) == 9 and len(sums) == 256
    assert A - 115 * H < N // 2 and (A - N // 2) // H == 3
    print("m, terminal bound, rank floor, pieces at ranks 21 and 24")
    # Nontrivial Fourier bound using pi > 3.14.
    assert 4**2 * 314**2 + 25600**2 < 82**2 * 314**2
    triples = 125**3 + 82 * (256 * 125 - 125**2)
    caps = (1, 1, 125 // 2, 1 + triples // (6 * 256))
    assert caps == (1, 1, 62, 2146)
    for m, terminal in enumerate(caps):
        rank = max(116, 1 + ((size - 1) // terminal).bit_length())
        pieces = [(size - 1) // (terminal * 2 ** (r - 1)) + 1 for r in (21, 24)]
        print(m, terminal, rank, *pieces)
    for j in (1, 77, 107):
        omitted = (166 * 4513044 - 1) // (167 - j)
        assert omitted // H == (1 if j <= 77 else 2)
        print("Profile II depth", j, "omissions <=", omitted)


def minimum_rank():
    """Test the extremal representation on the 122 witnesses over BLS."""
    p = P
    z = pow(7, (p - 1) // 256, p)
    assert pow(z, 128, p) == p - 1 and pow(z, 256, p) == 1
    h = H
    W = range(1, 125)
    B = frozenset([4, 5, 6, 10, 20, 40, 80, 124])
    assert sum(B) == 289

    def root(e):
        return pow(z, e % 256, p)

    def selected(w, bit):
        return root((128 - w) * (-1 if bit else 1))

    def omitted(w, bit):
        return selected(w, not bit)

    def locator(U):
        c = [1]
        for u in U:
            c = [(x - u * y) % p for x, y in zip([0] + c, c + [0])]
        return c

    def ev(c, x):
        v = 0
        for a in reversed(c):
            v = (v * x + a) % p
        return v

    # Check all local factors independently. The product laws then apply to every word.
    for w in W:
        u, v = omitted(w, False), omitted(w, True)
        assert u * v % p == 1
        for x, e in [(0, -2 * w), (1, -w), (-1, 128 - w)]:
            assert (x - v - (x - u) * root(e)) % p == 0
    cempty = locator(omitted(w, False) for w in W)
    a = cempty[0] * root(-66) % p
    b = ev(cempty, 1) * root(-33) % p
    d = ev(cempty, -1) * root(-33) % p
    s = sum(omitted(w, False) + omitted(w, True) for w in W) % p
    assert a == root(4) and b * d % p
    # Constraints in coefficient order. Restrict to columns 0,2,1 to see det=1.
    g0 = [1] + [0] * 123 + [-a]
    g1 = [1] * 124 + [1 - b]
    g2 = [0, 1] + [0] * 121 + [a, a * s % p]
    G = [g0, g1, g2]
    assert all(len(g) == 125 for g in G)
    assert [[g[j] for j in (0, 2, 1)] for g in G] == [[1, 0, 0], [1, 1, 1], [0, 0, 1]]
    print(
        "local factors checked",
        len(W),
        "constraints",
        len(G),
        "upper bound",
        125 - len(G),
    )

    # Exact signed subset-sum witnesses for the triangular minor.
    subsets = {0: frozenset()}
    witness = {}
    for w in W:
        delta = -w if w in B else w
        if w >= 4:
            witness[w] = B ^ (subsets[-delta] | {w})
            assert sum(witness[w]) == sum(B) and max(B ^ witness[w]) == w
        subsets.update({t + delta: U | {w} for t, U in subsets.items()})
        assert len(subsets) == w * (w + 1) // 2 + 1
    rows = [witness[w] for w in range(124, 3, -1)] + [B]
    assert len(set(rows)) == 122
    ordinary = [root(j) for j in range(256) if j not in (0, 128)]
    assert len(set(ordinary)) == 254
    common = {root(j) for j in (-3, -2, -1, 1, 2, 3)}
    pivots = [omitted(w, w in B) for w in range(124, 3, -1)] + [root(1)]
    assert len(set(pivots)) == 122
    parities = set()
    det = 1
    for i, U in enumerate(rows):
        chosen = {selected(w, w in U) for w in W} | common
        missed = {omitted(w, w in U) for w in W}
        assert len(chosen) == 130 and len(missed) == 124
        assert not chosen & missed and chosen | missed == set(ordinary)
        c = locator(missed)
        assert c[-1] == 1 and c[0] == a and ev(c, 1) == b
        assert all(sum(x * y for x, y in zip(c, g)) % p == 0 for g in G)
        values = {v: ev(c, v) for v in ordinary}
        assert {v for v in ordinary if values[v]} == chosen
        assert all(values[v] == 0 for v in pivots[:i])
        assert values[pivots[i]] != 0
        det = det * values[pivots[i]] % p
        # One column per reserved block, indexed by C(-1) = +/- d.
        m = ev(c, -1)
        parity = len(U) % 2
        parities.add(parity)
        assert m == (-1) ** parity * d % p
        assert m * ev(locator(chosen), -1) % p == prod(-1 - v for v in ordinary) % p
        indicators = [
            ((d * c[-1] + sign * m) * pow(2 * d, -1, p)) % p for sign in (1, -1)
        ]
        assert indicators == ([0, 1] if parity else [1, 0])
        hits = (
            h * sum(x != 0 for x in values.values())
            + (h - 1) * (c[-1] != 0)
            + 132 * sum(indicators)
        )
        assert hits == A
    assert parities == {0, 1} and det != 0
    print(
        "BLS rows",
        len(rows),
        "ordinary columns",
        len(ordinary),
        "reserved blocks",
        len(parities),
        "hits",
        hits,
    )
    print("triangular determinant modulo p", det)
    print("exact full-support minimum rank", len(rows))


def products(ratios):
    """Every exponent vector in {0,1,-1}^d, all-zero first, with repetitions."""
    if not ratios:
        yield 1
        return
    ratio = ratios[0]
    inverse = pow(ratio, -1, P)
    for u in products(ratios[1:]):
        yield u
        yield u * ratio % P
        yield u * inverse % P


def private():
    h = 2 * H
    c = A - 65 * h - 1
    assert c == 4194434 and c + 63 * h < N // 2
    z = pow(7, (P - 1) // 128, P)
    assert (P - 1) % N == 0 and pow(z, 64, P) == P - 1
    roots = [pow(z, i, P) for i in range(128)]
    blocks = [(i, 129 - i, i + 1, 128 - i) for i in range(2, 54, 2)]
    anchors = [1, *range(54, 61)]
    fixed = list(range(61, 74))
    labels = [v for b in blocks for v in b] + anchors + fixed
    assert len(labels) == len(set(labels)) and set(labels) <= set(range(1, 128))
    assert all(i + j == k + l for i, j, k, l in blocks)
    assert len(fixed) + 2 * len(blocks) == 65
    assert len(anchors) * h == 2 ** len(blocks) == 67108864
    mask = 2**64 - 1
    for a in anchors:
        diff = [(roots[a] - r) % P for r in roots]
        ratios = [
            diff[i] * diff[j] * pow(diff[k] * diff[l], -1, P) % P
            for i, j, k, l in blocks
        ]
        left = set()
        for index, u in enumerate(products(ratios[:13])):
            assert index == 0 or u != 1
            left.add(u & mask)
        for index, u in enumerate(products(ratios[13:])):
            assert index == 0 or (u & mask) not in left
        print("injective at anchor", a, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--private", action="count", help="check eight BLS anchors"
    )
    private = parser.parse_args().private
    if private and private > 1:
        parser.error("--private may be given at most once")
    if private:
        private()
    binary()
    minimum_rank()
