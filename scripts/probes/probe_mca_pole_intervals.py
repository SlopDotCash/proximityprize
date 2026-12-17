"""A field-size dependent half-rate MCA failure bound from signed pattern counts."""
from collections import Counter

from probe_half_marked_child import most
from probe_mca_pole import rows


def pool(right):
    counts = Counter()
    for cost in range(6):
        for weight, multiplicity, _ in rows(6, cost, 7, right, 131):
            counts[weight] += multiplicity
    assert sum(counts.values()) == 8213637
    return sorted(counts.items(), reverse=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pools = [pool(right) for right in (7, 8)]
    last = 2**256 + 1
    for g in range(20, 301):
        slots = 2**21 // g
        (count, _), right = max((most(p, slots), r) for r, p in enumerate(pools, 7))
        size = (count + 255) // 256
        fee = (64 * size // 2**128) + 1
        assert 64*size*(2**126 + fee-1) < fee*(2**254-256)
        assert 64*size < fee*2**128
        cutoff = min((size - fee + 1) * 2**128, 2**256)
        assert cutoff < last and slots*2*g <= 2**22
        if cutoff <= 2**254:
            break
        print(g, right, slots, size, fee, cutoff, round(cutoff / 2**256, 7), 520093697-g)
        last = cutoff


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
