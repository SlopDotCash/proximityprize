"""Exact lower bound on collisions among eighth-root evaluations."""

from collections import Counter
from itertools import product
from math import prod

V = 23131440265375767057820509590683571008
B = 154095187621958656428822154526901524485
LOW = 45080154765398123930898526594514963
HIGH = 45083227533264090948046736858154119


def children(a):
    assert a % 2 == 0
    return a // 2, 64 - a // 2


def patterns():
    for a in range(4, 64, 4):
        if a == 32:
            continue
        for u in children(a):
            v = 64 - u
            doubled = {u, *children(v)}
            counts = {b: 1 + (b in doubled) - (b == a) for b in range(1, 64)}
            assert sum(counts.values()) == 65 and counts[32] == 1
            for leaf in range(1, 64, 2):
                node, height = leaf, 0
                while node < 64:
                    height += counts[node]
                    node = min(2 * node, 128 - 2 * node)
                assert height == 6
            yield counts


def node_count(a, counts):
    if a % 2:
        left = right = Counter({0: 1})
    else:
        left = node_count(16 - a // 2, counts)
        right = node_count(16 + a // 2, counts)
    digits = [(-1, 0, 1) if counts[b] == 1 else (0,) for b in [a, 64 - a] * 2]
    totals = Counter()
    for diff in product(*digits):
        q = [diff[i] - diff[i - 1] for i in range(4)]
        ways = prod(2 if len(d) == 3 and not x else 1 for d, x in zip(digits, diff))
        val = left[q[3] - q[1]] * right[q[2] - q[0]] * ways
        if val:
            c = q[0] + q[2]
            assert c % 2 == 0 and sum(x != 0 for x in diff) % 2 == 0
            totals[c] += val
    return totals


def main():
    assert __debug__
    masks = list(patterns())
    assert len({tuple(c.values()) for c in masks}) == len(masks) == 28
    assert len({frozenset(a for a, b in c.items() if b != 1) for c in masks}) == 28
    # At the top hold both remaining free signs fixed within an ordered pair.
    pairs = 4 * sum(node_count(16, c)[0] for c in masks)
    assert pairs == 921033565638323686207518782017133898366976
    print("profile pairs", pairs)
    assert pairs > 256 * 155 * V
    print("ordered collisions at least", (pairs + 255) // 256)
    assert 4 * V < 402 * V // 100 < pairs // 256
    assert 1709 * 2453 + 2127 == 2**22
    assert 2127 + 325 == 2453 - 1
    goal = B + 1 - 3418 * LOW
    assert 0 < B + 1 - 3418 * HIGH <= goal
    assert 402 * 512 * goal <= 100 * V
    print("shifted image sufficient with lower pole bounds", goal)
    print("shifted image necessary with upper pole bounds", B + 1 - 3418 * HIGH)


if __name__ == "__main__":
    main()
