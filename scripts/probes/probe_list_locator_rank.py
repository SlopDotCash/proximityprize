#!/usr/bin/env python3
"""Exact rank and common-miss estimates for complementary locators."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod

from probe_list_relation_degrees import trial

B = 154095187621958656428822154526901524485
N = 1 << 30


def check(ok):
    if not ok:
        raise ArithmeticError("locator rank estimate failed")


def rank_test(den, t, min_r, min_loss, min_a, cutoff):
    D = t-N//den+1
    top = 1+(N-t)//D
    factors = [Q(1)+Q(t, j*D) for j in range(1, top)]
    largest = prod(factors)
    check(factors[0]**(min_r-2) < B)
    check(largest * factors[0]**(min_loss-1) < B)
    # A degree s costs 1-s/d units of the weighted loss.
    d = D-1
    mass = {2: 816, 4: 953, 8: 1386, 16: 958}[den]
    whole = (N-t+d-1)//d
    full = prod(1+Q(t, j*d) for j in range(1, whole+1))
    check((1+Q(t, d))**mass * full**100 < B**100)
    print("Rate 1/"+str(den), "weighted loss times 100 strictly exceeds", mass)
    penalty = Q(1)
    a = min_a-1
    for b in range(2, cutoff+1):
        u = t+(b-1)*D
        F = u*Q(u-t, u)**b
        check(a < F)
        penalty *= F/(F-a)
    cap = largest * penalty * factors[cutoff-1]**a
    check(cap < B)
    print("Rate 1/"+str(den), "rank at least", min_r, "loss at least", min_loss,
          "degree sum at least", min_a, "upper bound per thousand at", a,
          (cap*1000)//B+1, "if no larger degree sum")


def equality_examples():
    # Nonzero squares in F_257. Use the first s+q-1 fibres of X^2.
    for s, q in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        blocks = [(x, 257-x) for x in range(1, s+q)]
        sets = [set().union(*chosen) for chosen in combinations(blocks, s)]
        mu = trial(sets)
        check(mu == [0]*(len(sets)-q)+[2]*(q-1))
        check(len(sets) == prod(Q(s+j, j) for j in range(1, q)))
        print("Equality example", s, q, "population", len(sets), "profile", mu)


def nonuniform():
    # The greedy claim "mean missing fraction survives at each step" fails.
    sets = [{0, 1}]+[set(a) for a in combinations(range(2, 7), 2)]
    sites = set().union(*sets)
    # After selecting {0,1}, verify a strict shift in the mean.
    left = sites-sets[0]
    eligible = sets[1:]
    avg = sum(Q(len(left-s), len(left)*len(eligible)) for s in eligible)
    check(avg == Q(3, 5) < (11*Q(5, 7)-1)/10)
    print("After the first selection", avg, "versus initial", Q(5, 7))


def main():
    rank_test(2, 549453858, 25, 9, 18, 9)
    rank_test(4, 278921216, 28, 10, 30, 15)
    rank_test(8, 142606336, 32, 14, 96, 44)
    rank_test(16, 71303168, 32, 10, 57, 36)
    equality_examples()
    nonuniform()


if __name__ == "__main__":
    main()
