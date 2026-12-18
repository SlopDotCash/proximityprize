#!/usr/bin/env python3
"""Exact replay and optional coupled-exchange search for LowerRateExchange.lean.

No finite-field sampling or floating point. The replay independently sums
individual monomial contributions and slice moments, then compares rational
list charges by two implementations. Search is a heuristic for certificates,
not an optimality claim. Run from the repository root with assertions enabled.
"""

import argparse
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import prod

N = 2**30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B_BLS = P_BLS // 2**128
# budget, denominator, agreements, contact, weight, degree, rank, source, heights
ROWS = [
    (154095187621958656428822154526901524485, 4, 482450056, 100, 79, 179, 40700214, 43701522217108215,
        [179, 179, 179, 179, 179, 179, 179, 179, 178, 178, 178, 178, 178, 178, 178, 178, 177,
         177, 176, 176, 175, 174, 172, 167, 164, 154, 154]),
    (154095187621958656428822154526901524485, 8, 319748565, 97, 95, 230, 58989066, 63339027634717880,
        [230, 230, 230, 230, 230, 230, 230, 230, 229, 229, 229, 229, 229, 229, 229, 229, 228,
         228, 228, 227, 227, 226, 225, 224, 224, 221, 219, 216, 211, 203, 193, 193]),
    (154095187621958656428822154526901524485, 16, 212980414, 93, 110, 294, 76655870, 82308613872672762,
        [294, 294, 294, 294, 294, 294, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 292,
         292, 292, 292, 292, 291, 291, 290, 290, 289, 288, 287, 285, 284, 280, 276, 272, 262,
         251, 237, 237]),
    (170141183460469231731687303715884105728, 4, 482374739, 102, 81, 182, 45362072, 48707153939958591,
        [182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 181, 181, 181,
         181, 180, 180, 179, 178, 176, 172, 169, 161, 147, 147]),
    (170141183460469231731687303715884105728, 8, 319679475, 99, 97, 235, 65212266, 70021137757610295,
        [235, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 233, 233, 233, 233,
         233, 232, 232, 232, 231, 231, 230, 229, 227, 225, 222, 216, 211, 200, 186, 186]),
    (170141183460469231731687303715884105728, 16, 212916531, 96, 113, 302, 88398180, 94916823708392892,
        [302, 302, 302, 302, 302, 302, 302, 302, 302, 301, 301, 301, 301, 301, 300, 300, 300,
         299, 299, 299, 298, 297, 297, 296, 295, 294, 292, 290, 288, 285, 283, 278, 272, 263,
         252, 236, 219, 219]),
]

BASE_AGREEMENTS = [482450523, 319748869, 212980476, 482375059, 319679598, 212916712]


def triples(weight):
    for a in range(weight // 3 + 1):
        for j in range((weight - 3*a) // 2 + 1):
            for i in range(weight - 3*a - 2*j + 1):
                yield i, j, a


@lru_cache(None)
def moments(weight):
    out = [[0, 0, 0] for _ in range(weight // 3 + 1)]
    for i, j, a in triples(weight):
        x = i+j+a
        out[a][0] += 1
        out[a][1] += x
        out[a][2] += x*(x-1)//2
    return out


def source_moments(k, agreements, contact, weight, heights):
    z = sum(q*(h+1)-s for h, (q, s, _) in zip(heights, moments(weight)))
    t = sum(q*h*(h+1)//2-u for h, (q, _, u) in zip(heights, moments(weight)))
    return contact*agreements*z-(k-1)*t, z, t


def charge(k, agreements, degree, heights):
    def incidence(r):
        return prod(Fraction(N-k+j, agreements-k+j) for j in range(1, r+1))
    high = sum((h-a)*(1+2*k*(h-a-1))**3 for a, h in enumerate(heights[:-1]))
    low = sum(t*(1+2*k*max(0, t-1))**2 for t in range(degree+1))
    result = incidence(3)*high+incidence(2)*low
    # A separately cleared rational expression checks every sign and denominator.
    delta = agreements-k
    assert delta >= 0
    cleared = Fraction((N-k+1)*(N-k+2)*(high*(N-k+3)+low*(delta+3)),
                       (delta+1)*(delta+2)*(delta+3))
    assert result == cleared
    return result


def replay(row, old_agreements):
    budget, den, agreements, contact, weight, degree, rank, source, heights = row
    k = N//den
    assert den in (4, 8, 16) and N % den == 0
    assert k <= agreements <= N and 4 <= k
    assert weight+1 < 216 and weight <= min(heights) <= degree <= 320
    assert len(heights) == weight//3+1 and heights[0] == degree
    assert heights == sorted(heights, reverse=True)
    assert contact*agreements > (k-1)*degree
    assert budget in (B_BLS, 2**127)
    # Enumerate every source monomial, independently of the moment formula.
    direct_source = direct_rank = 0
    for i, j, a in triples(weight):
        x = i+j+a
        for t in range(x, heights[a]+1):
            direct_source += contact*agreements-(k-1)*t
        slack = weight-i-2*j-3*a
        allowance = min(3*slack, slack+i+j, (6*slack+3*i)//4)
        for b in range(min(degree+1-x, contact)):
            direct_rank += max(0, contact-b-min(3*b, allowance))
    assert direct_rank == rank and direct_source == source
    counted_source, z, t = source_moments(k, agreements, contact, weight, heights)
    assert counted_source == source and source > N*rank
    # For these six fixed supports, reducing A by one fails the dimension test.
    assert source-contact*z <= N*rank
    total = charge(k, agreements, degree, heights)
    assert total <= budget
    cap = [max(a for a, h in enumerate(heights) if t <= h)
           for t in range(degree+1)]
    assert all(t <= heights[a] for t, c in enumerate(cap) for a in range(c+1))
    print(f"1/{den}, A={agreements}, first failure >= {N-agreements+1}, "
          f"gain={old_agreements-agreements}, surplus={source-N*rank}, "
          f"floor(budget-charge)={(budget-total)//1}, predecessor_deficit={N*rank-source+contact*z}")


def search(row, steps):
    """Exact local improvement: move up to four levels and restore monotonicity.

    Contact, weight and maximum degree stay fixed. The last two ceilings agree,
    since the final slice does not incur a separate third-order stage. Every
    proposed move is checked at an exact integer agreement and rational budget.
    """
    budget, den, best, contact, weight, degree, rank, _, initial = row
    k = N//den
    heights = initial.copy()
    for _ in range(steps):
        chosen = None
        for a in range(len(heights)-1):
            for gain in range(1, 5):
                raised = heights.copy()
                raised[a] += gain
                for j in range(a-1, -1, -1):
                    raised[j] = max(raised[j], raised[j+1])
                if raised[0] != degree:
                    continue
                for b in range(len(heights)-1):
                    for loss in range(5):
                        candidate = raised.copy()
                        candidate[b] -= loss
                        for j in range(b+1, len(candidate)):
                            candidate[j] = min(candidate[j], candidate[j-1])
                        candidate[-1] = candidate[-2]
                        if candidate[0] != degree or min(candidate) < weight:
                            continue
                        _, z, t = source_moments(k, best, contact, weight, candidate)
                        needed = (N*rank+(k-1)*t)//(contact*z)+1
                        needed = max(needed, (k-1)*degree//contact+1)
                        if needed >= best or charge(k, best-1, degree, candidate) > budget:
                            continue
                        lo, hi = needed-1, best-1
                        while hi-lo > 1:
                            mid = (lo+hi)//2
                            if charge(k, mid, degree, candidate) <= budget:
                                hi = mid
                            else:
                                lo = mid
                        best, chosen = hi, candidate
        if chosen is None:
            break
        heights = chosen
        print("improved search candidate", den, best, heights)
    return best, heights


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so a repeated option silently
    re-aims the run at the second value and drops the first. Each
    such option names one value, so a second spelling is ambiguous,
    not an override. Seen options are tracked on the parser, not the
    namespace, so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--search", action=_SingleValueAction, type=int, default=0,
                        help="optional exact local search rounds per row; no optimality claim")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    if args.search < 0:
        parser.error("--search must be nonnegative")
    for row, old in zip(ROWS, BASE_AGREEMENTS):
        replay(row, old)
        if args.search:
            search(row, args.search)
    print("PASS: six source/rank counts, inverse staircases, rational budgets and fixed-support stops")


if __name__ == "__main__":
    main()
