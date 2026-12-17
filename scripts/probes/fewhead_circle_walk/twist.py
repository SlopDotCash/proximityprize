#!/usr/bin/env python3
"""Twist inequality (cubic-benefit survey 4.2): for alpha: j -> t*j + c (t odd), either alpha fixes every
fibre set, or sum_i |S_i cap alpha(S_i)| <= 2m.  twist_violations(lab, n, m) lists violating alphas."""
import sys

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

if __name__ == "__main__":
    n, m, lab = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    v = twist_violations(lab, n, m)
    print(len(v), v[:10])
