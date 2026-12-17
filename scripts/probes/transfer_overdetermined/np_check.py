#!/usr/bin/env python3
"""Check near-pencil classes against the characteristic-0 three-centre lemma.

Lemma (quarter-dyadic-parity.md, kernel-checked DyadicAntiperiodicReflection / DyadicParityLemma):
if Z_C/Z_B takes one value at three sites of one parity class, then B and C are each invariant
under i -> i + n/2 on the opposite parity class.  Consequence: if neither parity class carries
antipodal invariance of both B and C, every value class has at most 2 sites per parity, so at
most 4 sites.  For each line of nearpencil output print the class size, its parity split, and
whether B, C are antipodally invariant on the even / odd class; flag violations.
Usage: np_check.py n FILE
"""
import sys


def bits(m, n):
    return [i for i in range(n) if (m >> i) & 1]


def anti_inv(S, n, par):
    s = set(S)
    return all(((x + n // 2) % n in s) for x in S if x % 2 == par)


def main():
    if len(sys.argv) != 3 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    n = int(sys.argv[1])
    bad = tot = 0
    hist = {}
    for ln in open(sys.argv[2]):
        if ln.startswith("#"):
            continue
        tag, b, c, a = ln.split()
        B, C, A = bits(int(b, 16), n), bits(int(c, 16), n), bits(int(a, 16), n)
        ev = sum(1 for x in A if x % 2 == 0)
        od = len(A) - ev
        inv = [anti_inv(B, n, q) and anti_inv(C, n, q) for q in (0, 1)]
        # three sites in parity q force invariance on parity 1 - q
        viol = (ev >= 3 and not inv[1]) or (od >= 3 and not inv[0])
        key = (tag, len(A), (ev, od), tuple(inv))
        hist[key] = hist.get(key, 0) + 1
        tot += 1
        bad += viol
    for k, v in sorted(hist.items()):
        print("%s size=%d split=%s antipodal-invariant(even,odd)=%s : %d" % (k[0], k[1], k[2], k[3], v))
    print("lines %d, violations of the three-centre lemma: %d" % (tot, bad))


if __name__ == "__main__":
    main()
