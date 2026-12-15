"""Quarter-rate MCA at 189*2^22 errors on a larger interval of fields."""
from probe_quarter_padded_anchor import M, SLOTS, block, join, unpack, unordered_pairs


def branch(low):
    """Eight sibling pairs, each with common target low or low+1."""
    modes = ("raw", "opp", "quad")
    states = [(tuple(block(l, r, mode) for mode in modes), 1 + (l != r))
              for l in (low, low + 1) for r in range(low, l + 1)]
    for _ in range(2):
        states = combine(states)
    assert len(states) == 21 and sum(w for _, w in states) == 2**8
    assert states[-1][1] == states[0][1] == 1
    return states


def combine(states):
    return [(tuple(join(a, b) for a, b in zip(p, q)), w)
            for p, q, w in unordered_pairs(states)]


def scores():
    low, high = branch(2), branch(3)
    assert low[-1] == high[0]
    halves = combine(low[:-1] + high)
    assert sum(w for _, w in halves) == 511**2
    halves = [(tuple(unpack(a[0]) for a in p), w) for p, w in halves]
    # Discard low raw scores before computing pairwise penalties. Completeness
    # of the search is unnecessary for a lower bound on covered subsets.
    out = []
    total = 0
    for p, q, w in unordered_pairs(halves):
        total += w
        raw = sum(x*y for x, y in zip(p[0], reversed(q[0])))
        if raw < 3 * 10**33:
            continue
        opp, quad = (sum(x*y for x, y in zip(a, reversed(b)))
                     for a, b in zip(p[1:], q[1:]))
        assert max(opp, quad) <= raw
        out.append((4*raw - 2*opp - 4*quad, w, raw, opp, quad))
    assert total == 511**4
    return sorted(out, reverse=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    left = SLOTS
    counts = [0, 0, 0, 0]
    for value, w, *parts in scores():
        use = min(left, w)
        counts = [x + y*use for x, y in zip(counts, [value] + parts)]
        left -= use
        if not left:
            break
    assert not left and 4*(M - 2*SLOTS) >= M-1
    union, raw, opp, quad = counts
    assert union == 4*raw - 2*opp - 4*quad
    size = (union + 127)//128
    fee = 32*size//2**128 + 1
    assert 32*size*(2**127+fee-1) < fee*(2**255-256)
    assert 32*size < fee*2**128
    assert union == 25232817841648253996206041254472531319912
    assert size == 197131389387876984345359697300566650937 and fee == 19
    print("union, raw, opposite, quarter", *counts)
    print("size, fee, strict cutoff", size, fee, (size-fee+1)*2**128)
    print("cutoff divided by 2^255", (size-fee+1)/2**127)


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
