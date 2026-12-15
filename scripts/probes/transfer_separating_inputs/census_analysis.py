"""Post-process penum census files: classes, characteristic-0 test, separating invariants.

For every class (up to rotations, reflections and S3) of F_p split pencils with three full
fibres found by penum, record
  * whether it is a characteristic-0 pencil (exact test in Z[zeta_n]);
  * whether it is an x^2 pullback (all fibres antipodal);
  * Case I/II (fibre products distinct / equal) and (e_0, e_inf);
  * the parity-lemma violation indices (one, two) of pencil_tools.pl_violation;
  * whether the characteristic-0 2-adic identity (place above 2) holds.
Usage: python3 census_analysis.py RAWDIR n d p [p ...]   -> prints one summary line per (n,d,p)
and writes census_<n>_<d>.jsonl next to this script (one JSON record per accidental class).
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 4):
    _sys.exit("usage: census_analysis.py RAWDIR N D [P...]")

import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import (mask_to_set, canon_triple, fp_pencil, char0_pencil, antipodal,
                          is_prime, pl_violation, ramification, v2, gen_mu)


def two_adic_ok(T, n):
    for i in range(3):
        S = T[i]
        X, Y = [T[j] for j in range(3) if j != i]
        vals = {sum(2 ** v2((x - y) % n) for y in X) - sum(2 ** v2((x - y) % n) for y in Y) for x in S}
        if len(vals) != 1:
            return False
    return True


def load(rawdir, n, d, p):
    f = os.path.join(rawdir, "raw_%d_%d_%d.txt" % (n, d, p))
    lines = open(f).read().strip().split("\n")
    assert lines[-1].startswith("# done"), f
    g = int(lines[0].split("g=")[1].split()[0])
    classes = set()
    for ln in lines[1:]:
        if ln.startswith("#") or not ln.strip():
            continue
        a, b, c = (int(x, 16) for x in ln.split())
        classes.add(canon_triple((mask_to_set(a, n), mask_to_set(b, n), mask_to_set(c, n)), n))
    return g, sorted(classes)


def analyse(rawdir, n, d, p, out):
    g, classes = load(rawdir, n, d, p)
    assert g == gen_mu(n, p)
    tot = len(classes)
    c0 = pull = caseII = ram = adic = 0
    one_hist = {}
    two_hist = {}
    m_thr = n // 6 + 1
    k_thr = d + 1 - m_thr
    viol_m = viol_k = 0
    for T in classes:
        A, B, C = T
        assert fp_pencil(n, p, g, A, B, C) is not None
        is_c0 = char0_pencil(A, B, C, n)
        if is_c0:
            c0 += 1
            continue
        is_pull = all(antipodal(S, n) for S in T)
        pull += is_pull
        s = [sum(S) % n for S in T]
        cII = (s[0] == s[1] == s[2])
        caseII += cII
        e0, einf = ramification(n, p, g, A, B, C)
        ram += (e0, einf) != (1, 1)
        one, two = pl_violation(T, n)
        one_hist[one] = one_hist.get(one, 0) + 1
        two_hist[two] = two_hist.get(two, 0) + 1
        viol_m += one >= m_thr
        viol_k += two >= k_thr
        ok = two_adic_ok(T, n)
        adic += ok
        out.write(json.dumps({"n": n, "d": d, "p": p, "g": g, "T": T, "pullback": is_pull, "caseII": cII,
                              "e0": e0, "einf": einf, "pl_one": one, "pl_two": two, "two_adic": ok}) + "\n")
    acc = tot - c0
    print("n=%d d=%d p=%d v2(p-1)=%d logp/logn=%.2f | classes %d char0 %d accidental %d | pullback %d caseII %d "
          "ramified %d | 2-adic identity holds %d | PL(m=%d) violated %d, PL*(k=%d) violated %d | "
          "PL-one hist %s | PL-two hist %s"
          % (n, d, p, v2(p - 1), math.log(p) / math.log(n), tot, c0, acc, pull, caseII, ram, adic,
             m_thr, viol_m, k_thr, viol_k, dict(sorted(one_hist.items())), dict(sorted(two_hist.items()))))
    return acc


def main():
    rawdir = sys.argv[1]
    try:
        n, d = int(sys.argv[2]), int(sys.argv[3])
        ps = [int(x) for x in sys.argv[4:]]
    except ValueError:
        sys.exit("usage: census_analysis.py RAWDIR N D P [P...]")
    if (not ps or len(set(ps)) != len(ps) or n < 2 or n & (n - 1)
            or d < 1 or 3 * d > n or not os.path.isdir(rawdir)
            or any(p <= 2 or (p - 1) % n or not is_prime(p) for p in ps)):
        sys.exit("usage: census_analysis.py RAWDIR N D P [P...]")
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "census_%d_%d.jsonl" % (n, d)), "a") as out:
        for p in ps:
            analyse(rawdir, n, d, p, out)


if __name__ == "__main__":
    main()
