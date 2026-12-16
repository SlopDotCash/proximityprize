"""Exact replicas of the capped / truncated order-three list arithmetic (ThirdOrderCappedLists).

All functions use Python integers and natural subtraction (tsub), term for term as in Lean:

  countBelow(t, l)            SecondOrderBlockCounts.countBelow
  countBelow3(t, l)           ThirdOrderOriginBlocks.countBelow3
  fastBelow3(t, l)            ThirdOrderAllWidthLists.fastBelow3 (closed form, kernel replay)
  capBelow3(t, l, c)          ThirdOrderCappedLists.capBelow3: triples (b1,b2,b3) with
                              b1+b2+b3 <= t, b1+2b2+3b3 < l, b3 <= c
  fastCap3(t, l, c)           ThirdOrderCappedLists.fastCap3 (capBelow3 through fastBelow3)
  capBlock(m, W, v, c)        ThirdOrderCappedLists.capBlockBudget
  capSource(D, L, W, v, c)    ThirdOrderCappedLists.capSourceBudget
  topSum(K, v, e), lowSum(K, v)   the two natural sums of ThirdOrderTieredLists.tiered_eq
  tiered(A, k, K, v, e)       TieredSeparantLists.tieredSum (2^30) A k K v e 3 (a Fraction)

The capped support: exponents X^x Y0^a Y1^b1 Y2^b2 Y3^b3 with b1+2b2+3b3 <= W,
x + D(a+b1+b2+b3) < L, b3 <= c and a+b1+b2+b3 <= v.  Its origin rank is at most capBlock
(rows of block (t,z) as in ThirdOrderOriginBlocks, columns restricted by b3 <= c and t <= v);
its size is at least capSource; its certificate has jetDegree Q 3 <= c and jet degree <= v, so
the list is at most tiered(A, k, k, v, c).

Numpy prefix tables (Tables) are built by the recurrence countBelow3_succ and validated against
the direct definitions in selftest().
"""
from fractions import Fraction as Fr
import numpy as np

n = 2 ** 30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B_BLS = P_BLS // 2 ** 128
BUDGETS = {"bls": B_BLS, "255": 2 ** 127, "250": 2 ** 122, "246": 2 ** 118, "224": 2 ** 96}


def budget_of(key):
    """'bls' is floor(P_BLS/2^128); an integer e >= 128 is the budget 2^(e-128) of every prime
    p >= 2^e (so '255' is 2^127, '246' is 2^118, '224' is 2^96)."""
    if key == "bls":
        return B_BLS
    return 2 ** (int(key) - 128)


def tsub(a, b):
    return a - b if a > b else 0


# ------------------------------------------------------------------ Lean count definitions
def unrestricted(l):
    return (l - l // 2) * (l // 2 + 1)


def triangle(l):
    return l * tsub(l, 1) // 2


def countBelow(t, l):
    nn = min(l, 2 * t + 1)
    return tsub(unrestricted(nn), triangle(tsub(nn, t)))


def countBelow3(t, l):
    return sum(countBelow(t - c, tsub(l, 3 * c)) for c in range(t + 1))


def fullBelow(l):
    return (2 * (l * l * l) + 15 * (l * l) + 30 * l + 25) // 72


def fastBelow3(t, l):
    if l <= t + 1:
        return fullBelow(l)
    if l <= 2 * t + 3:
        return tsub(fullBelow(l), fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2))
                    + fullBelow(tsub(l, t + 3)))
    if l <= 3 * t:
        return tsub(fullBelow(l) + fullBelow(tsub(l, 2 * t + 3)) + fullBelow(tsub(l, 2 * t + 4))
                    + fullBelow(tsub(l, 2 * t + 5)),
                    fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2)) + fullBelow(tsub(l, t + 3)))
    return (t + 1) * (t + 2) * (t + 3) // 6


def capBelow3(t, l, c):
    """Direct definition: sum over b3 < min t c + 1."""
    return sum(countBelow(t - b, tsub(l, 3 * b)) for b in range(min(t, c) + 1))


def fastCap3(t, l, c):
    """Kernel form: if c < t then fastBelow3 t l - fastBelow3 (t-(c+1)) (l-3(c+1)) else fastBelow3 t l."""
    if c < t:
        return tsub(fastBelow3(t, l), fastBelow3(t - (c + 1), tsub(l, 3 * (c + 1))))
    return fastBelow3(t, l)


def capBlock(m, W, v, c, C3=fastBelow3, Cc=fastCap3):
    """capBlockBudget m W v c, summed over z < W+m-t (the other blocks have no rows)."""
    s = 0
    for t in range(v + 1):
        cw1 = Cc(t, W + 1, c)
        for z in range(tsub(W + m, t)):
            rows = tsub(C3(t, tsub(W + m, z + t)), C3(t, tsub(W, z + t)))
            cols = tsub(cw1, Cc(t, tsub(W, z), c))
            s += min(rows, cols)
    return s


def capSource(D, L, W, v, c, Cc=fastCap3):
    return sum(Cc(t, W + 1, c) * tsub(L, D * t) for t in range(v + 1))


# ------------------------------------------------------------------ list charges
def dsip(A, k, r):
    p = Fr(1)
    for t in range(r):
        p *= Fr(n - k + t + 1, A - k + t + 1)
    return p


def topSum(K, v, e):
    return sum(tsub(v, i) * (1 + 2 * K * tsub(tsub(v, i), 1)) ** 3 for i in range(e))


def lowSum(K, v):
    return sum(j * (1 + 2 * K * tsub(j, 1)) ** 2 for j in range(v + 1))


def tiered(A, k, K, v, e):
    return dsip(A, k, 3) * topSum(K, v, e) + dsip(A, k, 2) * lowSum(K, v)


def common3(A, k, K, v):
    return dsip(A, k, 3) * sum(j * (1 + 2 * K * tsub(j, 1)) ** 3 for j in range(v + 1))


# ------------------------------------------------------------------ fast numpy tables
class Tables:
    """pre3[t, l] = countBelow3(t, l) and cap(t, l, c), for l <= Lmax (clipped)."""

    def __init__(self, tmax, Lmax):
        self.tmax, self.Lmax = tmax, Lmax
        ls = np.arange(Lmax + 1, dtype=np.int64)
        cb = np.zeros((tmax + 1, Lmax + 1), dtype=np.int64)
        for t in range(tmax + 1):
            nn = np.minimum(ls, 2 * t + 1)
            un = (nn - nn // 2) * (nn // 2 + 1)
            x = np.maximum(nn - t, 0)
            tr = x * np.maximum(x - 1, 0) // 2
            cb[t] = un - tr
        pre = np.zeros_like(cb)
        pre[0] = cb[0]
        for t in range(1, tmax + 1):
            pre[t] = cb[t]
            pre[t, 3:] += pre[t - 1, :Lmax + 1 - 3]
        self.cb = cb
        self.pre3 = pre

    def C3(self, t, l):
        return self.pre3[t, np.clip(l, 0, self.Lmax)]

    def Cc(self, t, l, c):
        l = np.clip(l, 0, self.Lmax)
        if c < t:
            sh = 3 * (c + 1)
            return self.pre3[t, l] - self.pre3[t - (c + 1), np.clip(l - sh, 0, self.Lmax)]
        return self.pre3[t, l]


def selftest(verbose=True):
    for t in range(0, 40):
        for l in range(0, 130):
            a = countBelow3(t, l)
            assert a == fastBelow3(t, l), (t, l)
            for c in range(0, 15):
                assert capBelow3(t, l, c) == fastCap3(t, l, c), (t, l, c)
    # brute force of the capped count
    for t in range(0, 11):
        for c in range(0, 6):
            for l in range(0, 36):
                bf = sum(1 for b1 in range(t + 1) for b2 in range(t + 1) for b3 in range(t + 1)
                         if b1 + b2 + b3 <= t and b1 + 2 * b2 + 3 * b3 < l and b3 <= c)
                assert bf == capBelow3(t, l, c), (t, l, c)
    T = Tables(60, 200)
    for t in range(61):
        for l in range(0, 201):
            assert int(T.C3(t, l)) == fastBelow3(t, l)
            for c in (0, 3, 7, 20, 70):
                assert int(T.Cc(t, l, c)) == fastCap3(t, l, c)
    # the in-tree uncapped literals (c >= W/3 is the uncapped family)
    assert capBlock(91, 51, 123, 51 // 3) == 11486325   # ThirdOrderAllWidthLists.blsBlock0
    assert capSource(2 ** 29 - 1, 91 * 730024147, 51, 123, 17) == 12333347557410909
    if verbose:
        print("capcore selftest: capBelow3 = fastCap3 = brute force; tables = definitions; "
              "in-tree uncapped block/source literals reproduced")


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        sys.exit("usage: capcore.py")
    if not __debug__:
        sys.exit("Run with assertions enabled")
    print("command: python3 capcore.py")
    selftest()
