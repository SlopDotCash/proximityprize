"""Check the exact expansion and thresholds in band-rank-barrier.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import defaultdict
from math import comb

if __package__:
    from .tilted_hilbert_slices import direct_rank
else:
    from tilted_hilbert_slices import direct_rank


def mul(*factors):
    """Multiply polynomials in w,j indexed by the two exponents."""
    out = {(0, 0): 1}
    for factor in factors:
        new = defaultdict(int)
        for (u, v), a in out.items():
            for (i, j), b in factor.items():
                new[u+i, v+j] += a*b
        out = new
    return out


def expansion():
    def linear(c, j=0):
        return {(0, 0): c, (1, 0): 1, (0, 1): j}

    # Substitute d=w+1. Multiply the entire difference by 2400.
    first = mul({(0, 0): 5}, *(linear(i) for i in range(1, 6)))
    second = mul({(0, 1): 50}, *(linear(i) for i in range(1, 5)))
    # In 400 times the bracket replace d by 1+w.
    bracket = {(0, 0): 9, (1, 0): -12, (0, 1): -84,
               (2, 0): 4, (1, 1): 16, (0, 2): -44}
    third = mul(bracket, *(linear(i, 1) for i in range(2, 5)))
    coeff = {k: first[k]+second[k]-third[k] for k in first.keys() | second.keys() | third.keys()}
    assert {k: v for k, v in coeff.items() if v < 0} == {(3, 2): -16}
    assert coeff[4, 1] == 22 and coeff[2, 3] == 80 and 4*22*80 >= 16**2
    for d in range(1, 12):
        for j in range(12):
            a = 600*comb(d+4, 5)+1200*j*comb(d+3, 4)
            b = 6*comb(j+d+3, 3)*(4*(d*d+4*j*d-11*j*j)-20*d-100*j+25)
            assert sum(c*(d-1)**x*j**y for (x, y), c in coeff.items()) == a-b
    print("Small-cap expansion and AM-GM comparison passed.")


def rank_control():
    """Check each binary lower bound against small origin matrices."""
    blocks = 0
    for m, W, c, B in ((4, 4, 1, 10), (7, 6, 2, 14), (8, 7, 2, 15), (6, 8, 0, 15)):
        for t in range(11):
            triples = [(i, j, r, i+2*j+3*r) for i in range(t+1)
                       for j in range(t-i+1) for r in range(min(c, t-i-j)+1)
                       if i+2*j+3*r <= W and 2*i+5*j+8*r <= B]
            groups = {(j, r): i for i, j, r, _ in triples}
            total = 0
            for y in range(t-m+1, W+1):
                binary = sum(min(max(0, b+1-max(0, y-2*j-3*r)),
                                 max(0, min(b+1, m+y-t-2*j-3*r)))
                             for (j, r), b in groups.items())
                assert direct_rank(m, t, y, triples) >= binary
                total += binary
                blocks += 1
            assert total == sum(max(0, m-t+2*i-groups[j, r]) for i, j, r, _ in triples)
            if t <= m:
                assert total >= sum(m-t+max(0, 2*i+j+r-m) for i, j, r, _ in triples)
    print(blocks, "origin blocks checked against the binary lower bound.")


def ceilings():
    n = 2**30
    assert 2*7**5 > 8**5
    for den, errors in ((2, 429496730), (4, 703720185), (8, 861220200), (16, 951680205)):
        D = n//den-1
        A = n-errors
        assert 3125*(A-1)**5 <= 3888*n*D**4 < 3125*A**5
        print("1/"+str(den), "agreement at least", A, "test ceiling", errors)
    D = n//2-1
    for failure in (524287967, 524287870):
        A = n-failure+1
        assert all(A**(s+2) <= n*D**(s+1) for s in range(1, 28))
        assert A**30 > n*D**29
        print("1/2 agreement", A, "requires order at least 28")


if __name__ == '__main__':
    expansion()
    rank_control()
    ceilings()
