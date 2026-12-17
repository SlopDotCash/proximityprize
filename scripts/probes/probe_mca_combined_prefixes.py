#!/usr/bin/env python3
"""Integer checks and small examples for mca-combined-prefixes.md."""

from itertools import product

from probe_mca_private_subsets import B
from probe_mu64_unit_lattice import require


def certificate():
    length = B-40
    r = 124
    lower = max(0, length**2-2**(r+1)*length)**2
    suffix = 3**r*5**(256-r)
    require(11*suffix < lower < 12*suffix, "preimage margin")
    print("at least", (lower+suffix-1)//suffix, "preimages")


def count(x, y, r):
    classes = {}
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            c = tuple(u+v for u, v in zip(a[:r], b[:r]))
            classes.setdefault(c, []).append((i, j))
    loss = good = 0
    for entries in classes.values():
        m = len({i for i, _ in entries})+len({j for _, j in entries})
        g = sum(i != k and j != l for i, j in entries for k, l in entries)
        require(g >= max(0, len(entries)-m)**2, "separate pairs")
        loss += m
        good += g
    require(loss <= 2**r*(len(x)+len(y)), "binary charge")
    require(3**r*good >= max(0, len(x)*len(y)-2**r*(len(x)+len(y)))**2,
            "combined tag")


def controls():
    words = list(product((0, 1), repeat=4))
    families = [words, words[1:], words[::2], words[3:]+words[4:],
                words[:1]*20, words[1:6]*3, []]
    for x, y, r in product(families, families, range(5)):
        count(x, y, r)
    print("245 binary controls passed")


if __name__ == "__main__":
    certificate()
    controls()
