"""Referee check of transfer-point-counting 2.1: within monomial-set Wronskians with unmixed
S-places, P/(na) <= (w1 + w2)/M + (M - 1) x / 2 with M + 1 = |Lambda| <= (w1+1)(w2+1).
At y = 3/4 the forced lower bound on x = chi/(na) is 2 (y - (w1+w2)/M)/(M-1); maximise it."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
best = []
y = Fraction(3, 4)
for w1 in range(0, 12):
    for w2 in range(0, 12):
        for M in range(2, (w1 + 1) * (w2 + 1)):
            if M < max(w1, w2):   # need at least the extreme points
                continue
            xb = 2 * (y - Fraction(w1 + w2, M)) / (M - 1)
            best.append((xb, w1, w2, M))
best.sort(reverse=True)
for row in best[:6]:
    print('x >=', row[0], '=', float(row[0]), ' widths', row[1:3], ' M', row[3])
