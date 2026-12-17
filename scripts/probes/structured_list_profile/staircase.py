#!/usr/bin/env python3
"""Plain structured-list staircase at n = 2^30 for the four prize rates.

Families (all valid over every field containing mu_n, characteristic arbitrary):
  U(s): unreserved product family.  Agreement t = k + h exactly (h = n/s, k = m h, m = rho s).
        Agreement sets = unions of m+1 fibres of x -> x^h whose quotient labels have a fixed
        product; list >= max_r #{(m+1)-subsets of Z/s with sum = r}.
        Lean: Frontier/SmoothPowerListDescent.smooth_list_exceeds (hyp. s*B < C(s, m+1)).
  R(s): reserved product family (Al Kindi).  Agreement t in [k+h+1, k+2h-1]
        (h-1 sites of one reserved fibre + m+1 fibres avoiding it, fixed product);
        list >= max_r #{(m+1)-subsets of Z/s minus {0} with sum = r}.
        Lean: Frontier/SmoothReservedProductList.smooth_list_exceeds (hyp. s*B < C(s-1, m+1)).
Exact class counts use the Ramanujan-sum formula, checked against a direct DP for s <= 64.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: staircase.py")

from math import comb, log2
import sys

N_LOG = 30
n = 1 << N_LOG
RATES = [(1, 2), (1, 4), (1, 8), (1, 16)]


def ramanujan_pow2(d, r):
    """Ramanujan sum c_d(r) for d a power of two."""
    if d == 1:
        return 1
    i = d.bit_length() - 1
    half = d >> 1
    if r % d == 0:
        return half
    if r % half == 0:
        return -half
    return 0


def count_unreserved(s, j, r):
    """# j-subsets of Z/s (s power of 2) with element sum = r mod s."""
    tot = 0
    d = 1
    while d <= s:
        if j % d == 0:
            tot += (-1) ** (j + j // d) * comb(s // d, j // d) * ramanujan_pow2(d, r)
        d <<= 1
    assert tot % s == 0
    return tot // s


def count_reserved(s, j, r):
    """# j-subsets of Z/s minus {0} with element sum = r mod s."""
    tot = 0
    d = 1
    while d <= s:
        q = j // d
        tot += (-1) ** (j + q) * comb(s // d - 1, q) * ramanujan_pow2(d, r)
        d <<= 1
    assert tot % s == 0
    return tot // s


def max_class(fun, s, j):
    # the class count depends on r only through v2(r) (Ramanujan sums), so test r = 0 and 2^i
    cands = [0] + [1 << i for i in range(s.bit_length())]
    best = None
    for r in cands:
        c = fun(s, j, r % s)
        if best is None or c > best[0]:
            best = (c, r % s)
    return best


def dp_check(s, j, reserved):
    # direct DP over elements: counts[size][sum]
    import itertools
    elems = range(1, s) if reserved else range(s)
    cnt = [[0] * s for _ in range(j + 1)]
    cnt[0][0] = 1
    for a in elems:
        for size in range(min(j, s) - 1, -1, -1):
            row, nxt = cnt[size], cnt[size + 1]
            for sm in range(s):
                if row[sm]:
                    nxt[(sm + a) % s] += row[sm]
    return cnt[j]


def selfcheck():
    for s in [4, 8, 16, 32, 64]:
        for j in range(1, s):
            for reserved in (False, True):
                if reserved and j > s - 1:
                    continue
                d = dp_check(s, j, reserved)
                f = count_reserved if reserved else count_unreserved
                for r in range(s):
                    assert d[r] == f(s, j, r), (s, j, r, reserved, d[r], f(s, j, r))
    print("formula self-check passed (s <= 64, all j, r)")


def lg(x):
    if x <= 0:
        return float('-inf')
    if x < 2 ** 1000:
        return log2(x)
    b = x.bit_length()
    return b - 1000 + log2(x >> (b - 1000))


def staircase(rate, exact_limit=2 ** 12):
    a, b = rate
    rows = []
    for hl in range(0, 28):
        h = 1 << hl
        s = n // h
        if s * a % b:
            continue
        m = s * a // b
        k = m * h
        if m < 1 or m + 1 > s - 1:
            continue
        if s <= exact_limit:
            U = max_class(count_unreserved, s, m + 1)
            R = max_class(count_reserved, s, m + 1) if h >= 2 else None
        else:
            U = (None, None)
            R = (None, None) if h >= 2 else None
        # log2 estimates (exact formula main term)
        lU = lg(comb(s, m + 1)) - log2(s) if s <= 2 ** 16 else None
        lR = (lg(comb(s - 1, m + 1)) - log2(s) if s <= 2 ** 16 else None) if h >= 2 else None
        rows.append(dict(h=h, s=s, m=m, k=k, U=U, R=R, lU=lU, lR=lR))
    return rows


def fmt_big(x):
    if x is None:
        return "-"
    return str(x)


if __name__ == "__main__":
    selfcheck()
    for rate in RATES:
        a, b = rate
        k = n * a // b
        print(f"\n=== rate {a}/{b}, k = {k} ===")
        print("h | s | t=k+h: U(s) [log2] | t in [k+h+1,k+2h-1]: R(s) [log2] | e at t=k+h | e at t=k+2h-1")
        for row in staircase(rate):
            h, s = row['h'], row['s']
            U, R = row['U'], row['R']
            lU = row['lU']
            lR = row['lR']
            # for huge s, give log2 via Stirling-free bit length of the binomial (exact main term)
            if lU is None:
                # log2 C(s, m+1) ~ s*H(rho) - 0.5*log2(2 pi s rho(1-rho)) ; give entropy estimate
                from math import pi
                rho = a / b
                H = -(rho * log2(rho) + (1 - rho) * log2(1 - rho))
                lU = s * H - 0.5 * log2(2 * pi * s * rho * (1 - rho)) - log2(s)
                lR = lU if h >= 2 else None
            e1 = n - k - h
            e2 = n - k - 2 * h + 1 if h >= 2 else None
            Us = fmt_big(U[0]) if U and U[0] is not None and U[0] < 10 ** 40 else "~2^%.1f" % lU
            Rs = ("-" if R is None else (fmt_big(R[0]) if R[0] is not None and R[0] < 10 ** 40 else "~2^%.1f" % lR))
            print(f"{h} | {s} | {Us} [{lU:.2f}] | {Rs} [{(lR if lR is not None else float('nan')):.2f}] | {e1} | {e2}")
