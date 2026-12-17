#!/usr/bin/env python3
"""Check the finite counts and degree arithmetic in mca-transverse-lines.md."""

PRIME = 52435875175126190479447740508185965837690552500527637822603658699938581184513
M = 2**22
J = set(range(1, 128)) - {32, 64} - set(range(92, 104))
BLOCKS = {a for i in range(1, 25) for a in (i, 64-i, 64+i, 128-i)}


def counts(indices, modulus):
    """Number of subsets of each prescribed parity and sum modulo modulus."""
    table = [[0] * modulus for _ in range(2)]
    table[0][0] = 1
    for j in indices:
        table = [[row[x] + table[1-parity][(x-j) % modulus] for x in range(modulus)]
                 for parity, row in enumerate(table)]
    return table


def main():
    assert len(J) == 113 and len(BLOCKS) == 96 and BLOCKS <= J
    assert len(J - BLOCKS) == 17
    assert {32, 96}.isdisjoint(J)
    primary = counts(sorted(J), 256)[0][0]
    branches = counts(range(1, 25), 64)[0][22]
    assert primary == 20282409603651670423947245320288
    assert branches == 131298
    deletion = 2**40
    assert primary * 2*M > PRIME // 2**128 + deletion
    assert (branches - 2) * (2*M - 1) > deletion
    # Upper bound on the number of forbidden translates at any one step.
    assert 2*M * (2**113 + 2**24)**2 + 2**113 * 2**24 < PRIME
    for switch in [(1, -2, -3, 4), (1, -5, -6, 10), (7, -8, -11, 12)]:
        assert sum(switch) == 0 and {abs(i) for i in switch} <= J
    # Count disjoint copies of each switch with arbitrary forced signs on 1..12.
    free = counts(sorted(J - set(range(1, 13))), 256)
    assert min(map(min, free)) > deletion
    assert all(min(map(min, counts(sorted(J - {j}), 256))) > deletion for j in J)
    assert (128 + 18) * (M // 4) <= (34 + 5)*M
    assert 128 * (M // 4 - 1) + 127 == 32*M - 1
    assert 128 * M - 1 + 4*M + 1 == 132*M
    assert 128 * M - 1 + 4*M - 4*M - 3*M < 128*M
    assert 2**40 < branches * (2*M - 113)
    print("Primary masks, labels", primary, primary * 2*M)
    print("Extra lines, labels", branches, branches * 2*M)
    print("Remaining extra labels", branches * 2*M - deletion)


if __name__ == "__main__":
    main()
