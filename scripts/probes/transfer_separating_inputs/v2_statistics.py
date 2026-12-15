"""Input (c): do accidental F_p pencils depend on v2(p-1)?

Reads penum census files raw_<n>_<d>_<p>.txt (directory given on the command line), counts
classes (rotations, reflections, S3) that are not characteristic-0 pencils, and compares with the
generic first moment  E = #{unordered disjoint triples} / (2n) * p^{-(d-1)}.  Prints per-prime rows
and the observed/predicted totals grouped by v2(p-1) - log2(n) (0 means mu_n is the full 2-Sylow
subgroup of F_p^*, the situation of P2; >= 1 is the situation of P1).
Usage: python3 v2_statistics.py RAWDIR n d   (writes v2_statistics_<n>_<d>.out)
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 4):
    _sys.exit("usage: v2_statistics.py RAWDIR N D")

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import mask_to_set, canon_triple, char0_pencil, v2


def triples(n, d):
    return math.factorial(n) // (math.factorial(d) ** 3 * math.factorial(n - 3 * d) * 6)


def main():
    rawdir = sys.argv[1]
    try:
        n, d = int(sys.argv[2]), int(sys.argv[3])
    except ValueError:
        sys.exit("usage: v2_statistics.py RAWDIR N D")
    if (n < 2 or n & (n - 1) or d < 1 or 3 * d > n
            or not os.path.isdir(rawdir)):
        sys.exit("usage: v2_statistics.py RAWDIR N D")
    nu = n.bit_length() - 1
    files = sorted((int(f.split("_")[3].split(".")[0]), f) for f in os.listdir(rawdir)
                   if f.startswith("raw_%d_%d_" % (n, d)) and f.endswith(".txt"))
    if not files:
        sys.exit(f"no census files raw_{n}_{d}_<p>.txt in {rawdir}: "
                 "nothing to compare")
    T = triples(n, d)
    c0cache = {}
    rows = []
    groups = {}
    for p, f in files:
        lines = open(os.path.join(rawdir, f)).read().strip().split("\n")
        if not lines[-1].startswith("# done"):
            continue
        cl = set()
        for ln in lines[1:]:
            if ln.startswith("#") or not ln.strip():
                continue
            a, b, c = (int(x, 16) for x in ln.split())
            cl.add(canon_triple((mask_to_set(a, n), mask_to_set(b, n), mask_to_set(c, n)), n))
        acc = 0
        for C3 in cl:
            if C3 not in c0cache:
                c0cache[C3] = char0_pencil(*C3, n)
            acc += not c0cache[C3]
        E = T / (2 * n) * p ** (-(d - 1))
        e = min(v2(p - 1) - nu, 3)
        groups.setdefault(e, [0, 0.0, 0])
        groups[e][0] += acc
        groups[e][1] += E
        groups[e][2] += 1
        rows.append("p=%d v2(p-1)-nu=%d accidental=%d generic_first_moment=%.3g" % (p, v2(p - 1) - nu, acc, E))
    rows.append("grouped by min(v2(p-1)-nu, 3): " + "; ".join(
        "%d: primes %d, observed %d, predicted %.4g, ratio %.3f" % (e, g[2], g[0], g[1], g[0] / g[1] if g[1] else float('nan'))
        for e, g in sorted(groups.items())))
    text = "\n".join(rows)
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "v2_statistics_%d_%d.out" % (n, d)), "w") as fo:
        fo.write(text + "\n")


if __name__ == "__main__":
    main()
