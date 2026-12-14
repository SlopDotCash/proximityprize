"""The simultaneous two-pole anchor and the sizes of the three active regions."""

from itertools import product
from math import prod

from probe_mca_permuted_axes import ERROR, mass
from probe_padded_deep_mca import BLS, check

P = BLS
B = P // 2**128
M = 2**22
G = 2453
Z = pow(7, (P - 1) // 256, P)
LOW = 45080154765398123930898526594514963
HIGH = 45083227533264090948046736858154119


def chain(j):
    while j:
        yield j
        if j % 2:
            break
        j //= 2


def occupation():
    row = [1] * 128
    for b in (5, 7):
        for j in (2 * b, 128 - 2 * b):
            row[j] = 0
        for j in (b, 128 - b, 64 - b, 64 + b):
            row[j] = 2
    check(sum(row[1:]) == 131, "size")
    for a in range(1, 128, 2):
        j, s = a, 0
        while j:
            check(row[j] == row[128 - j], "siblings")
            s += row[j]
            j = 0 if j == 64 else min(2 * j, 256 - 2 * j)
        check(s == 7, "path sum")
    return row


def all_phases(row, fixed):
    """Recover one actual orientation per phase."""
    check(all(row[j] == 1 for j in fixed), "fixed singleton")
    free = [j for j in range(1, 128) if row[j] == 1 and j not in fixed]
    masks = {(sum(j * s for j, s in fixed.items()) % 512, sum(fixed.values()) % 4): 0}
    for j in free:
        masks = {
            ((w + a * j) % 512, (p + a) % 4): signs | ((a == 1) << j)
            for (w, p), signs in masks.items()
            for a in (-1, 1)
        }
    check(len(masks) == 512, "phase count")
    pairs = {}
    for key, bits in masks.items():
        single = {j: 1 if bits & (1 << j) else -1 for j in free} | fixed
        roots = [pow(Z, j * s, P) for j, s in single.items()] + [
            pow(Z, j * s, P)
            for j in range(1, 128)
            if row[j] == 2
            for s in (-1, 1)
        ]
        check(len(set(roots)) == len(roots) == 131, "simple roots")
        check((pow(Z, 32, P) in roots) == (fixed[32] == 1), "eighth root")
        vals = tuple(prod((a - y) % P for y in roots) % P for a in (0, 1, -1))
        check(all(vals), "pole values")
        pairs[key] = vals
    check(len(set(pairs.values())) == 512, "distinct residue phases")
    return pairs


def test_carries():
    # A positive carry on a protected chain cannot end in a zero leaf.
    for s in (-1, 0, 1):
        x = 1 + (1 - s)
        check(x % 2 or x == 2, "propagation")
    for negative, old_root, top in product((False, True), (-1, 1), [(0, 0), (-1, 1), (-1, -1)]):
        q = (1 - old_root) // 2
        a, b = top[::-1] if negative else top
        left, right = 1 - a + q, 1 - b - q
        if not (left % 2 or right % 2):
            check(left == 2 or (negative and right == 2), "forced carry")


def run():
    check(pow(Z, 128, P) == P - 1, "root order")
    row = occupation()
    fixed = set(chain(64)) | {96}
    for j in (32, 96):
        fixed.update(128 - i for i in chain(j))
    ordinary = all_phases(row, {32: -1})
    anchors = all_phases(row, dict.fromkeys(fixed, 1))
    check(anchors == ordinary, "locator normalization")
    print("All", len(anchors), "phases reached, using fixed positive signs at", sorted(fixed))
    test_carries()
    cap = (mass(32) + ERROR) // 512
    check(3419 * (3 * cap) ** 2 + 1 < P and 3419 * cap + 1 < P, "field room")
    check(1709 * G + 2127 == M and M - 325 - 1709 * G == 1802, "pole capacities")
    check(M - G + 2127 + 325 == M - 1, "blank count")
    target = 132 * M + G - 1
    check(130 * M + M - 1 >= 128 * M, "ordinary uniqueness for the anchor")
    check(130 * M + M - 1 + 3419 * G >= target, "anchor size")
    check(253 * M + M - 1 >= target, "infinity size")
    check(2 * (3419 - (M + 1 - G) // G) - 3419 == 3, "shared groups")
    print("Uniform upper bound on masks in each palette", cap)
    print("Remaining sufficient shifted image", B - 1 - 3418 * LOW)
    print("Remaining necessary shifted image for this count", B - 1 - 3418 * HIGH)


if __name__ == "__main__":
    run()
