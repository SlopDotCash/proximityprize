"""Exact checks for binary-pole-rank.md. Use --private for the BLS-only test."""

import argparse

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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--private", action="store_true", help="check eight BLS anchors"
    )
    if parser.parse_args().private:
        private()
    binary()
