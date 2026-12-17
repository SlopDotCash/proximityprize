"""Check odd-exponent half-rate examples and the possible one-zero fibers."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


# At n = 2^i, p = u * 2^116 + 1, the chosen budget is n/4.
CASES = (
    (7, 131125, 3), (9, 524377, 3), (11, 2097295, 3),
    (13, 8388627, 5), (15, 33554985, 11), (17, 134217765, 7),
    (19, 536871021, 5), (21, 2147483683, 3), (23, 8589934657, 3),
    (25, 34359738535, 3), (27, 137438953521, 5),
    (29, 549755814061, 3), (31, 2199023255817, 5),
)


def check_instance(i, u, a):
    n, p = 2**i, u*2**116 + 1
    h, budget = n//4, p//2**128
    loc = (h-2)//3
    assert h == 3*loc+2 and loc >= 4 and budget == h
    # Proth certificate. Every prime divisor has 2^116 dividing its predecessor.
    assert u % 2 == 1 and 0 < u < 2**116 and pow(a, (p-1)//2, p) == p-1
    z = pow(a, (p-1)//n, p)
    assert pow(z, n, p) == 1 and pow(z, n//2, p) == p-1
    # At lower rates the old granularity ladder is sufficient.
    for den in (4, 8, 16):
        assert 3*(budget-1) <= n-n//den and budget+1 <= n-n//den
    print(f"2^{i} p={p} generator={z} first={h}")


def check_local():
    # Counts of every local possibility in a finite test window, including l=2,3.
    allowed = set()
    for ell in range(2, 65):
        for j in range(1, ell+1):
            for delta in (0, 1):
                for beta in range(2, 4+delta) if j == 1 else range(1, 4+delta):
                    if j < ell and beta > delta:
                        continue
                    for sigma in (0, 1):
                        for i in range(1, (3*ell+1 if j == 1 else 1)+1):
                            if beta*j >= 2 and 3+delta*j == sigma*i+beta*j:
                                allowed.add((ell, j, i, sigma, beta-delta))
    assert allowed == {(2, 2, 1, 1, 1), (3, 3, 1, 0, 1)}
    for e in range(2, 10000):
        assert 3*(1+e//5) <= e+1
    print("Local possibilities", sorted(allowed))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_local()
    for row in CASES:
        check_instance(*row)
