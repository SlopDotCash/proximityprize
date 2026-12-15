"""Replay the half-rate sibling counts by ordinary integer convolutions."""

import argparse
import ast
from collections import Counter
from itertools import product
from pathlib import Path

FRONTIER = Path(__file__).resolve().parents[3] / "ArkLib/Research/ProximityGap/Frontier"
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def states():
    # Count masks directly, without the 17-type partition or the Lean digit packing.
    for mask in range(1 << 14):
        x = [((mask >> (2 * j)) & 3).bit_count() for j in range(7)]
        if all(x[0] + x[1 + j // 2] + x[3 + j] == 3 for j in range(4)):
            yield x[0], x[1] - x[2] + 2, sum(x)


def power_nine(hist, last):
    acc = Counter({(0, 0): 1})
    for _ in range(9):
        nxt = Counter()
        for (s, t), a in acc.items():
            for (u, v), b in hist.items():
                if t + v <= last and s + u <= 129:
                    nxt[s + u, t + v] += a * b
        acc = nxt
    return acc


def case(tag, q, gain):
    source = (FRONTIER / "SiblingCensusStronger.lean").read_text()
    literal = source.split(f"def {tag}Table ", 1)[1].split(":=", 1)[1].split("def ", 1)[0]
    table = ast.literal_eval(literal.strip().replace("!", ""))
    mask = ast.literal_eval(source.split(f"def {tag}Mask : Finset ℕ := ", 1)[1].splitlines()[0])
    blocks = list(states())
    assert len(blocks) == 272
    vectors = Counter((0, table[i][j][k]) for i, j, k in product(range(5), repeat=3))
    pairs = Counter(
        (s + t, table[i][j][a - b + 2])
        for (a, i, s), (b, j, t) in product(blocks, repeat=2)
    )
    full = power_nine(pairs, max(mask))
    signatures = power_nine(vectors, max(mask))
    size = sum(full[129, r] for r in mask)
    volume = sum(signatures[0, r] for r in mask)
    check = f"population {tag}Tax {tag}Mask = {size} ∧\n    volume {tag}Tax {tag}Mask = {volume}"
    assert check in source
    least = (size * 2 + 255) // 256
    assert least > q // 2**128
    assert 2**22 // (2 * volume) == gain
    print(tag, "assignments", size, "signatures", volume, "list >=", least,
          "first failure <=", 125 * 2**22 + 1 - gain)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    case("full", 2**256 - 1, 5)
    case("half", 2**255 - 1, 26)
    case("bls", BLS, 37)
