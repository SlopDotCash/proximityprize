#!/usr/bin/env python3
"""Orbit representatives of a-subsets of Z/n under the DIHEDRAL group i -> +-i + b.

This is the correct symmetry group for the three-fibre-pencil property over F_p: rotations
x -> zeta^b x and the inversion x -> x^{-1} preserve collinearity of monic locators, but the
power maps x -> x^t (t != +-1) do NOT over F_p (they are not field automorphisms there).  A
subset is a representative iff its bitmask is numerically minimal in its 2n-element orbit.

usage: gen_dihedral_reps.py n a > reps_n_a.txt    (one hex mask per line, matching reps.c format)
"""
import sys, itertools

def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    n, a = int(sys.argv[1]), int(sys.argv[2])
    full = (1 << n) - 1
    # precompute the 2n dihedral permutations as bit-position maps
    perms = []
    for inv in (0, 1):
        for b in range(n):
            perm = [0] * n
            for i in range(n):
                j = ((-i if inv else i) + b) % n
                perm[i] = j
            perms.append(perm)
    reps = []
    for comb in itertools.combinations(range(n), a):
        x = 0
        for i in comb:
            x |= 1 << i
        isrep = True
        for perm in perms:
            y = 0
            for i in comb:
                y |= 1 << perm[i]
            if y < x:
                isrep = False
                break
        if isrep:
            reps.append(x)
    for x in reps:
        sys.stdout.write("%x\n" % x)
    sys.stderr.write("n=%d a=%d: %d dihedral reps\n" % (n, a, len(reps)))

if __name__ == "__main__":
    main()
