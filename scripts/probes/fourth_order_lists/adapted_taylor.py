"""Check order-three list profiles by counting Taylor-adapted rows and columns.

From this directory, run
    python3 adapted_taylor.py
or check an additional profile at a fixed rate 1/r with
    python3 adapted_taylor.py bls 2 111 62 149 14
Arguments are budget name ('bls' or a lower prime bit exponent), r, m, W, v, c.
A final integer argument optionally requests verification at that agreement.

This checks integer arithmetic for a written rank upper bound. The small modular
rank examples test the implementation only. They do not certify the large ranks.
"""
import sys
from functools import lru_cache
from itertools import product
from math import comb
from typing import NamedTuple

import numpy as np

from capcore import budget_of, capBelow3, capSource, n, tiered


# One line per support. The last two entries are expected agreement and rank.
PROFILES = {
    "bls": [
        (2, 111, 62, 149, 14, 729016329, 28596302),
        (4, 104, 82, 186, 19, 482659202, 47676895),
        (8, 101, 99, 238, 23, 319765419, 69986874),
        (16, 99, 117, 309, 25, 212866994, 98950106),
    ],
    "255": [
        (2, 113, 63, 152, 14, 728968659, 30924492),
        (4, 107, 84, 191, 19, 482576115, 53902382),
        (8, 103, 101, 244, 23, 319695976, 76759997),
        (16, 99, 118, 311, 27, 212787177, 102643983),
    ],
}


def gain(a, i, j, R, C):
    """Gain in least V weight from a U0, i U1, j U2 with R weight, C cap free."""
    A = np.minimum(a, R)
    P = np.minimum(np.minimum(A, C), i // 3)
    bonus = np.minimum.reduce([
        A + P, (i + j + A) // 2, (i + C + 2*A) // 3,
        (R + i) // 2, i + j, i + C,
    ])
    return np.minimum(2*a + np.minimum(C, a), R + bonus)


def blocks(m, W, v, c):
    """Yield t, number of eligible jet monomials, V columns, R rows by y.

    For y=1-m,...,W the column condition is w + a + gain - m < y <= w.
    The row condition is w + t - m < y <= w + t - 4b3 - max(0,b2-c).
    At y=1-m+s the left inequality holds iff its unshifted value <= s.
    Capping interval length losses by m makes empty intervals cancel.
    """
    i, j, h = np.ogrid[:W+1, :W//2+1, :min(c, W//3)+1]
    b1, b2, b3 = np.nonzero(i + 2*j + 3*h <= W)
    w = b1 + 2*b2 + 3*b3
    d = b1 + b2 + b3
    width = m + W

    def intervals(lo, hi):
        starts = np.bincount(lo, minlength=width)[:width]
        stops = np.bincount(hi + m, minlength=width)[:width]
        return np.cumsum(starts - stops)

    for t in range(v+1):
        ok = d <= t
        i, j, h, wt = b1[ok], b2[ok], b3[ok], w[ok]
        a = t - d[ok]
        delta = gain(a, i, j, W-wt, c-h)
        cols = intervals(wt + np.minimum(m, a+delta), wt)
        loss = 4*h + np.maximum(j-c, 0)
        rows = intervals(wt+t, wt+t - np.minimum(m, loss))
        yield t, len(i), cols, rows


def rank_bound(m, W, v, c):
    """Sum the block minima. Return also S0,S1 for N = m A S0 - (k-1) S1."""
    if m <= 0 or min(W, v, c) < 0:
        raise ValueError("expected m positive and W, v, c nonnegative")
    rank = S0 = S1 = 0
    for t, count, cols, rows in blocks(m, W, v, c):
        assert count == capBelow3(t, W+1, c)
        assert min(cols.min(), rows.min()) >= 0
        # One block has at most binom(t+3, 3) columns. Sum as Python ints.
        rank += sum(map(int, np.minimum(cols, rows)))
        S0 += count
        S1 += t * count
    return rank, S0, S1


class Check(NamedTuple):
    agreement: int
    errors: int
    rank: int
    source: int
    surplus: int
    charge_ceiling: int
    budget: int
    minimal: bool


def verify_profile(budget, r, m, W, v, c, agreement=None):
    """Verify the requested agreement, or find the least one for this bound.

    Use budget='bls' or the exponent e in a prime lower bound 2^e.
    All inequalities, including the rational list charge, are exact.
    """
    if (budget != "bls" and int(budget) < 128) or r not in (2, 4, 8, 16):
        raise ValueError("expected bls or exponent >= 128, r in 2, 4, 8, 16")
    k, B = n // r, budget_of(budget)
    D = k - 1
    rank, S0, S1 = rank_bound(m, W, v, c)
    first = max(k, D*v // m + 1, (n*rank + D*S1) // (m*S0) + 1)

    def fits(A):
        return first <= A <= n and tiered(A, k, k, v, c) <= B

    if agreement is None:
        # The charge is decreasing in A while the support is increasing.
        lo, hi = first, n
        while lo < hi:
            mid = (lo + hi) // 2
            if fits(mid):
                hi = mid
            else:
                lo = mid + 1
        agreement = lo
    A = agreement
    if not fits(A):
        raise ValueError(f"profile fails at A={A} with rank bound {rank}")
    N = capSource(D, m*A, W, v, c, Cc=capBelow3)
    assert N == m*A*S0 - D*S1 and n*rank < N
    charge = tiered(A, k, k, v, c)
    ceil = -(-charge.numerator // charge.denominator)
    assert ceil <= B
    return Check(A, n-A, rank, N, N - n*rank, ceil, B, not fits(A-1))


# Each tuple gives a U polynomial, numbers of U1 and U2 consumed alongside
# one U0, maximum weight increase, extra U3 cap, and gain in least V weight.
MOVES = (
    ({"0": 1, "1": -1}, 0, 0, 1, 0, 1),
    ({"0": 1, "1": -1, "2": 1}, 0, 0, 2, 0, 2),
    ({"0": 1, "1": -1, "2": 1, "3": -1}, 0, 0, 3, 1, 3),
    ({"01": 1, "11": -1, "02": 1}, 1, 0, 1, 0, 2),
    ({"01": 1, "11": -1, "12": 1, "03": -1}, 1, 0, 2, 1, 3),
    ({"02": 1, "12": -1, "22": 1, "03": 1, "13": -1}, 0, 1, 2, 1, 3),
    ({"0111": 1, "1111": -1, "0112": 1, "0022": 1, "0013": -1},
     3, 0, 1, 1, 3),
)


def check_moves():
    """Confirm each leading monomial and valuation by formal expansion over Z."""
    # U0 = V0, U1 = V0-V1, U2 = V2-V1, U3 = V2-V3
    expansions = (("0",), ("0", "1"), ("2", "1"), ("2", "3"))

    def weight(key):
        return sum(map(int, key))

    for poly, i, j, cost, cap, delta in MOVES:
        lead = "0" + "1"*i + "2"*j
        assert poly[lead] == 1
        assert all(len(x) == len(lead) for x in poly)
        assert all(x == lead or weight(x) > weight(lead) for x in poly)
        assert max(map(weight, poly)) == weight(lead) + cost
        assert max(x.count("3") for x in poly) == cap
        out = {}
        for x, coeff in poly.items():
            for term in product(*(expansions[int(d)] for d in x)):
                mon = "".join(sorted(term))
                sign = (-1)**(mon.count("1") + mon.count("3"))
                out[mon] = out.get(mon, 0) + sign*coeff
        assert min(weight(x) for x in out if out[x]) == j + delta


def check_gain():
    """Cross-check the closed form against a small exhaustive packing problem."""
    @lru_cache(None)
    def optimum(a, i, j, R, C):
        if not a:
            return 0
        options = [0]
        for _, di, dj, cost, cap, delta in MOVES:
            if i >= di and j >= dj and R >= cost and C >= cap:
                options.append(delta + optimum(a-1, i-di, j-dj, R-cost, C-cap))
        return max(options)

    grid = np.indices((6, 12, 6, 9, 6))
    formula = gain(*grid)
    for args in np.ndindex(formula.shape):
        assert int(formula[args]) == optimum(*args), args


def small_rank(m, W, t, c, y, prime=65537):
    """Rank modulo a prime by direct origin substitution before any basis change."""
    pivots = {}
    for h in range(min(t, c)+1):
        for j in range(t-h+1):
            for i in range(t-h-j+1):
                w = i + 2*j + 3*h
                if not y <= w <= W:
                    continue
                x, a = w-y, t-h-j-i
                col = {}
                for e in range(a+1):
                    for p in range(a-e+1):
                        for q in range(a-e-p+1):
                            r = a-e-p-q
                            tau = x+a+q+2*r
                            if tau + 3*e < m:
                                coeff = (-1)**q * comb(a, e)*comb(a-e, p)*comb(a-e-p, q)
                                col[tau, e, p+i, q+j, r+h] = coeff % prime
                while col:
                    pivot = min(col)
                    factor = col[pivot]
                    if not factor:
                        del col[pivot]
                    elif pivot in pivots:
                        for row, entry in pivots[pivot].items():
                            col[row] = (col.get(row, 0) - factor*entry) % prime
                    else:
                        inv = pow(factor, -1, prime)
                        pivots[pivot] = {row: coeff*inv % prime for row, coeff in col.items()}
                        break
    return len(pivots)


def selftest():
    check_moves()
    check_gain()
    for params in [(4, 3, 4, 1), (6, 4, 6, 1), (8, 5, 8, 1), (10, 6, 10, 2),
                   (10, 6, 10, 1), (3, 6, 5, 0), (6, 0, 4, 0)]:
        m, W, v, c = params
        total = 0
        for t, _, cols, rows in blocks(*params):
            for y, bound in enumerate(np.minimum(cols, rows), 1-m):
                actual = small_rank(m, W, t, c, y)
                assert actual <= bound, (params, t, y, actual, bound)
                total += actual
        if params == (10, 6, 10, 2):
            assert total == 775


def main(args):
    if args:
        # Refuse invalid profile arguments before printing the
        # command line: a bogus integer tracebacked in int(), and an
        # unknown budget, unsupported rate or impossible m/W/v/c
        # tracebacked as a ValueError from verify_profile/rank_bound.
        if len(args) not in (6, 7):
            raise SystemExit("usage: adapted_taylor.py [budget r m W v c [agreement]]")
        if not all(x.isascii() and x.isdigit() for x in args[1:]):
            raise SystemExit("usage: adapted_taylor.py [budget r m W v c [agreement]]")
        try:
            r, m, W, v, c = map(int, args[1:6])
            agreement = int(args[6]) if len(args) == 7 else None
        except ValueError:
            raise SystemExit("r, m, W, v, c and agreement must be integers") from None
        if args[0] != "bls":
            if not args[0].isdecimal():
                raise SystemExit(f"budget must be 'bls' or an integer exponent >= 128, got {args[0]!r}")
            try:
                exponent = int(args[0])
            except ValueError:
                # A digit string past the int conversion limit (4300
                # digits) raised here as a traceback instead of a refusal.
                raise SystemExit(f"budget must be 'bls' or an integer exponent >= 128, got {args[0]!r}") from None
            # budget_of materialises 2**(exponent - 128) and the result
            # is printed, so an exponent past any prime this probe can
            # name (the BLS prime is 255 bits) is refused before that
            # computation instead of exhausting memory on it.
            if exponent < 128 or exponent > 4096:
                raise SystemExit(f"budget must be 'bls' or an integer exponent from 128 to 4096, got {args[0]!r}")
        if r not in (2, 4, 8, 16):
            raise SystemExit(f"r must be one of 2, 4, 8, 16, got {r}")
        if m < 1 or min(W, v, c) < 0:
            raise SystemExit(f"need m >= 1 and W, v, c >= 0, got m={m} W={W} v={v} c={c}")
        if agreement is not None and agreement < 1:
            raise SystemExit(f"agreement must be positive, got {agreement}")
        try:
            result = verify_profile(args[0], r, m, W, v, c, agreement)
        except ValueError as error:
            raise SystemExit(str(error)) from error
        # Print the command line only once the profile verifies: a
        # profile that fails verification (an agreement below the
        # first feasible one, or a budget its charge exceeds) is an
        # invalid-argument refusal, and refusals print nothing.
        print("command: python3 adapted_taylor.py", *args)
        print(result)
        return
    print("command: python3 adapted_taylor.py")
    selftest()
    print("Moves, gain formula, and small origin blocks checked")
    for key, profiles in PROFILES.items():
        for r, m, W, v, c, A, rank in profiles:
            check = verify_profile(key, r, m, W, v, c)
            assert check.minimal and (check.agreement, check.rank) == (A, rank), check
            print(f"[{key} rate 1/{r}] m={m} W={W} v={v} c={c}", check)


if __name__ == "__main__":
    main(sys.argv[1:])
