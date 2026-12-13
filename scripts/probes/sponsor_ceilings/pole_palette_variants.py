"""Test smaller locator supports and alternative path sums at half rate.

The search fixes a cost cutoff of five and charges each difference vector
two labels. See pole-palette.md for the scope of this negative result.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: pole_palette_variants.py")
from collections import Counter, defaultdict

if __package__:
    from .pole_palette import BLS, W, best, choices, join, merge
else:
    from pole_palette import BLS, W, best, choices, join, merge


def histograms():
    states = {(0, ((0, 0, 1),)): 1}
    for _ in range(5):
        nxt = Counter()
        for left, right, d, cost, freq in join(states, 5):
            tab = merge(left, right, d)
            if tab:
                nxt[cost, tab] += freq
        states = nxt
    indexed = {tab: {(u, s): w for u, s, w in tab} for _, tab in states}
    # Each reduction in size reserves one more site in the inverse pair at the root.
    pools = [(130, W), (129, (1, 1, 0)), (128, (1, 0, 0))]
    hist = defaultdict(Counter)
    for left, right, d, _, freq in join(states, 5):
        counts = Counter()
        for a, b, mult in choices(d):
            for u, s, w in left:
                for root in (0, 1, 2):
                    target = u+a+root
                    if target not in (6, 7, 8):
                        continue
                    for size, weights in pools:
                        if weights[root]:
                            z = indexed[right].get((target-root-b, size-root-s-a-b), 0)
                            if z:
                                counts[size, target] += weights[root]*mult*w*z
        for key, count in counts.items():
            hist[key][count] += freq
    return hist


def main():
    target = {(128, 6): (10, 27, 31), (128, 7): (0, 7, 8), (128, 8): (0, 0, 0),
              (129, 6): (6, 31, 43), (129, 7): (11, 29, 34), (129, 8): (0, 7, 8),
              (130, 6): (7, 20, 23), (130, 7): (34, 115, 131), (130, 8): (15, 51, 60)}
    hist = histograms()
    assert set(hist) == set(target)
    for key, pop in sorted(hist.items()):
        gains = []
        available = sum(v*k for k, v in pop.items())
        for budget in (2**128-1, 2**127-1, BLS//2**128):
            if available <= 256*budget:
                gains.append(0)
            else:
                fields, mass = best(pop, 256*budget)
                assert mass > 256*budget
                gains.append(2**21//fields)
        assert tuple(gains) == target[key]
        print(key, gains, flush=True)


if __name__ == '__main__':
    main()
