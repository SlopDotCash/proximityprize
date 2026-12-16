"""The referee's falsification test for option 4(b): characteristic-0 degree-8 pencils on mu_32.

Input: penum output of `./penum 32 8 1000033 2 affine` (A runs over representatives of the affine
group x -> u x + s, u odd; every characteristic-0 class is met, since characteristic-0 pencils are
stable under the Galois action zeta -> zeta^u), and the full dihedral census `./penum 16 4 65537`.
Checks:
  1. every class found is an F_p pencil, and its characteristic-0 status (exact test in Z[zeta_32]);
  2. every characteristic-0 class found is an x^2-pullback (all three fibres antipodal);
  3. the closure of the found characteristic-0 classes under the affine group, as dihedral x S3
     classes, equals the set of x^2-pullbacks of the characteristic-0 degree-4 classes on mu_16.
Usage: python3 census_32_8_char0.py RAWDIR    (writes census_32_8_char0.out)
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 2):
    _sys.exit("usage: census_32_8_char0.py RAWDIR")

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import mask_to_set, canon_triple, fp_pencil, char0_pencil, antipodal, gen_mu
from census_analysis import load


def main():
    rawdir = sys.argv[1]
    n, d, p = 32, 8, 1000033
    f = os.path.join(rawdir, "aff_32_8_1000033.txt")
    try:
        with open(f) as source:
            lines = source.read().strip().split("\n")
    except OSError:
        sys.exit("usage: census_32_8_char0.py RAWDIR")
    if len(lines) < 2 or not lines[0].strip():
        sys.exit("usage: census_32_8_char0.py RAWDIR")
    assert lines[-1].startswith("# done") and "mode=affine" in lines[0]
    g = int(lines[0].split("g=")[1].split()[0])
    assert g == gen_mu(n, p)
    found = set()
    for ln in lines[1:]:
        if ln.startswith("#") or not ln.strip():
            continue
        a, b, c = (int(x, 16) for x in ln.split())
        found.add(canon_triple((mask_to_set(a, n), mask_to_set(b, n), mask_to_set(c, n)), n))
    out = []
    c0 = []
    for T in sorted(found):
        assert fp_pencil(n, p, g, *T) is not None
        if char0_pencil(*T, n):
            c0.append(T)
    out.append("affine-mode classes found: %d; characteristic 0: %d; accidental: %d"
               % (len(found), len(c0), len(found) - len(c0)))
    pull = [all(antipodal(S, n) for S in T) for T in c0]
    out.append("characteristic-0 classes that are x^2-pullbacks: %d of %d" % (sum(pull), len(c0)))
    # affine closure as dihedral classes
    closure = set()
    for T in c0:
        for u in range(1, n, 2):
            closure.add(canon_triple(tuple(tuple(sorted(u * x % n for x in S)) for S in T), n))
    # pullbacks of the characteristic-0 degree-4 classes on mu_16
    g16, cl16 = load(rawdir, 16, 4, 65537)
    base = [T for T in cl16 if char0_pencil(*T, 16)]
    pulled = set()
    for T in base:
        lifted = tuple(tuple(sorted([x for x in S] + [x + 16 for x in S])) for S in T)
        # exponent x on mu_16 (generator g^2) has square roots with exponents x and x + 16 on mu_32
        pulled.add(canon_triple(lifted, n))
    out.append("degree-4 characteristic-0 classes on mu_16: %d; their x^2-pullbacks: %d dihedral classes on mu_32"
               % (len(base), len(pulled)))
    out.append("affine closure of the found characteristic-0 classes: %d dihedral classes; equal to the pullbacks: %s"
               % (len(closure), closure == pulled))
    text = "\n".join(out)
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "census_32_8_char0.out"), "w") as fo:
        fo.write(text + "\n")


if __name__ == "__main__":
    main()
