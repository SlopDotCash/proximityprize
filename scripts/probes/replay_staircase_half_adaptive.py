#!/usr/bin/env python3
"""Exact, solver-independent replay of StaircaseHalfAdaptive.lean.

The search used integer optimization only to propose height sequences.
This verifier and the Lean proofs consume no solver claim of optimality.
Memory use is bounded by the small height arrays (well below 26 GiB).
"""

import argparse
from fractions import Fraction
from math import prod

N = 2**30
K = N // 2
D = K - 1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513

ROWS = [{'num': 15,
  'exp': 123,
  'A': 728847584,
  'm': 106,
  'W': 61,
  'v': 142,
  'H': [142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        142,
        141,
        141,
        139,
        137,
        135,
        129,
        129],
  'rank': 25396708,
  'source': 27269507625088654,
  'high': 7293006180274152072289278572766431804,
  'low': 116634718331476853787731881,
  'budget': 159503721180699638396776682052207982881,
  'field': 54276303776065898389843660578151277004149974526786490737873919151254836084736,
  'floor': 344894241},
 {'num': 1,
  'exp': 127,
  'A': 728802862,
  'm': 107,
  'W': 61,
  'v': 144,
  'H': [144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        144,
        143,
        143,
        142,
        142,
        140,
        138,
        134,
        134],
  'rank': 25987514,
  'source': 27903880754333883,
  'high': 7773362233953904780381250478632077928,
  'low': 123354069375935883289569480,
  'budget': 170128351178418167767755282575662902079,
  'field': 57891678019348764591206530199471356510537666740765755937925960177220294017024,
  'floor': 344938963},
 {'num': 5,
  'exp': 125,
  'A': 728655930,
  'm': 112,
  'W': 64,
  'v': 150,
  'H': [150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        150,
        149,
        147,
        145,
        140,
        140],
  'rank': 32571733,
  'source': 34973632083651008,
  'high': 9694837989069443737772092324728277865,
  'low': 145261653222452732362763325,
  'budget': 212669953983265917136855074484045001889,
  'field': 72367835314392791336664488432365790033919644787311253018283405096829671440384,
  'floor': 345085895},
 {'num': 3,
  'exp': 126,
  'A': 728548366,
  'm': 116,
  'W': 67,
  'v': 156,
  'H': [156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        156,
        155,
        155,
        154,
        153,
        152,
        150,
        146,
        140,
        140],
  'rank': 39592148,
  'source': 42511745340883242,
  'high': 11613491124527706313926456975065877590,
  'low': 169965336889610437750960086,
  'budget': 255187448723402043578666492969845454316,
  'field': 86835789060114863880652315370818419441827640272860357859519123362751075844096,
  'floor': 345193459},
 {'num': 7,
  'exp': 125,
  'A': 728447983,
  'm': 120,
  'W': 68,
  'v': 161,
  'H': [161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        161,
        160,
        159,
        157,
        154,
        150,
        150],
  'rank': 44562438,
  'source': 47848553577781977,
  'high': 13528161281990262539916299368287702230,
  'low': 192852131557626322857505521,
  'budget': 297726710460495496839162958350600990637,
  'field': 101311149731082336460269635586165874837161083433970765004395364169039292137472,
  'floor': 345293842},
 {'num': 31,
  'exp': 123,
  'A': 728389258,
  'm': 122,
  'W': 70,
  'v': 164,
  'H': [164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        164,
        163,
        163,
        162,
        162,
        161,
        159,
        155,
        148,
        148],
  'rank': 49738718,
  'source': 53406541912948428,
  'high': 14964162168210919373281659370812214680,
  'low': 207649060495157056587707610,
  'budget': 329633144098004136225324310289855280275,
  'field': 112168346489259624584756744748655041736041820964298920376710568230414345830400,
  'floor': 345352567}]


def direct_rank(m, w, v):
    """Sum each individual truncated contact length, without progression formulas."""
    total = 0
    for a in range(w // 3 + 1):
        for j in range((w - 3*a) // 2 + 1):
            for i in range(w - 3*a - 2*j + 1):
                z = w - i - 2*j - 3*a
                allowance = min(3*z, z+i+j, (6*z+3*i)//4)
                for b in range(max(0, v+1-a-j-i)):
                    total += max(0, m-b-min(3*b, allowance))
    return total


def source_by_degree(m, w, hits, heights):
    """Count every eligible jet monomial by total degree, then its X coefficients."""
    counts = [0] * (heights[0]+1)
    for a, height in enumerate(heights):
        for j in range((w - 3*a)//2+1):
            for i in range(w-3*a-2*j+1):
                for t in range(i+j+a, height+1):
                    counts[t] += 1
    return sum(count * max(0, m*hits-D*t) for t, count in enumerate(counts))


def source_by_progressions(m, w, hits, heights):
    """Independent summation order and closed arithmetic progression."""
    total = 0
    for a, h in enumerate(heights):
        for i in range(w-3*a+1):
            for j in range((w-3*a-i)//2+1):
                start = a+i+j
                count = h-start+1
                assert count >= 0 and D*h < m*hits
                total += count*m*hits-D*count*(start+h)//2
    return total


def replay(row):
    m, w, v, hits, h = (row[key] for key in ('m', 'W', 'v', 'A', 'H'))
    c = w//3
    assert len(h) == c+1 and h[0] == v and h == sorted(h, reverse=True)
    assert w <= min(h) <= v <= 320 and w+1 < 216
    assert K <= hits <= N and D*v < m*hits
    rank = direct_rank(m, w, v)
    source = source_by_degree(m, w, hits, h)
    assert rank == row['rank']
    assert source == row['source'] == source_by_progressions(m, w, hits, h)
    assert N*rank < source
    # Each tabulated agreement is minimal for its fixed source shape.
    assert source_by_degree(m, w, hits-1, h) <= N*rank

    def g(order, degree):
        return degree*(1+2*K*max(0, degree-1))**order

    high = sum(g(3, h[a]-a) for a in range(c))
    low = sum(g(2, t) for t in range(v+1))
    assert (high, low) == (row['high'], row['low'])
    incidence = lambda r: prod(Fraction(N-K+j, hits-K+j) for j in range(1, r+1))
    charge = incidence(3)*high+incidence(2)*low
    x, y = N-K, hits-K
    num = (x+1)*(x+2)*((x+3)*high+(y+3)*low)
    den = (y+1)*(y+2)*(y+3)
    assert charge == Fraction(num, den)
    budget = (num+den-1)//den
    assert budget == row['budget'] and budget-1 < charge <= budget
    assert budget <= row['num']*2**row['exp']
    assert row['field'] == budget*2**128
    assert BLS < row['field'] < 2**256
    assert row['field']//2**128 == budget
    assert (row['field']-1)//2**128 == budget-1
    assert row['floor'] == N-hits+1
    return source-N*rank


def main():
    print('simple field cutoff, first-failure floor, exact dimension surplus')
    for row in ROWS:
        surplus = replay(row)
        print(f"{row['num']}*2^{row['exp']+128}, {row['floor']}, {surplus}")
    assert ROWS[1]['floor']-344938524 == 439
    assert ROWS[-1]['floor']-344938524 == 414043
    print('All six profiles verified using integers and Fraction; no optimality claim.')


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    main()
