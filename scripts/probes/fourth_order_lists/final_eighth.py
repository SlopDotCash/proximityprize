"""Exact eighth-rate checks after separating reducible cubics in final-eighth.md."""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import ceil

if __package__:
    from . import strict_graph as sg
else:
    import strict_graph as sg

A = 310710570
LAST = (410000000, 494264430, 951200000, 77233340, 426310210)


def reducible(d):
    """Choose a linear constituent and partition the remaining last degree two."""
    return max(
        sg.graph.terminal(i, b, 1) + sg.graph.partition(d - i, 18 - b, 2)
        for b in range(4, 11)
        for i in range((b + 3) // 4, d + 1 - (21 - b) // 4)
    )


def verify():
    splits = {d: reducible(d) for d in (28, 29)}
    assert [ceil(v) for v in splits.values()] == [
        39527945914409417115869471168088275083,
        41372009586192897464782003041875253743,
    ]
    primary, special, worst, cell = sg.certify(A, LAST, splits)
    assert primary == 49993654
    assert special < worst <= sg.budget and cell == (23, 19, 3)
    assert sg.N + 1 - A == 763031255


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
