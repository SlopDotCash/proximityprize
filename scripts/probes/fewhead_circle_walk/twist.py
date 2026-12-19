#!/usr/bin/env python3
"""Twist inequality (cubic-benefit survey 4.2): for alpha: j -> t*j + c (t odd), either alpha fixes every
fibre set, or sum_i |S_i cap alpha(S_i)| <= 2m.  twist_violations(lab, n, m) lists violating alphas.
Usage: twist.py n m lab, with n = 2^nu and lab a length-n string over ACB. (see README.md)."""
import argparse

def twist_violations(lab, n, m):
    S = {ch: {j for j in range(n) if lab[j] == ch} for ch in "ACB"}
    bad = []
    for t in range(1, n, 2):
        for c in range(n):
            if t == 1 and c == 0:
                continue
            img = {ch: {(t * j + c) % n for j in S[ch]} for ch in "ACB"}
            if all(img[ch] == S[ch] for ch in "ACB"):
                continue
            tot = sum(len(S[ch] & img[ch]) for ch in "ACB")
            if tot > 2 * m:
                bad.append((t, c, tot))
    return bad

def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("n", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("lab")
    args = ap.parse_args()
    # Out-of-domain values used to certify nothing or worse: a non-power-of-two
    # or n < 2 is outside the n = 2^nu labelling domain (n = 0 scanned no
    # alphas and printed 0), m < 0 reported alphas with tot = 0 as violations
    # of tot <= 2m, a labelling longer than n had its extra positions silently
    # ignored (shorter crashed with IndexError), and characters outside ACB.
    # were silently treated as unused.
    if args.n < 2 or args.n & (args.n - 1):
        ap.error("n must be a power of two at least 2 (n = 2^nu)")
    if args.m < 1:
        ap.error("m must be positive (the degree bound)")
    if len(args.lab) != args.n:
        ap.error("lab must have exactly n characters")
    if any(ch not in "ACB." for ch in args.lab):
        ap.error("lab characters must be drawn from ACB. (A/C/B fibres, . unused)")
    v = twist_violations(args.lab, args.n, args.m)
    print(len(v), v[:10])


if __name__ == "__main__":
    main()
