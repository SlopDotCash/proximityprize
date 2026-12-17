#!/usr/bin/env python3
"""Equal-product census for split pencils on mu_n in F_p (lane 15).

If the three fibres of a pencil Z_C = alpha Z_A + (1 - alpha) Z_B have the same product, the
constant coefficients agree and one of the d - 1 field conditions is automatic.  For subsets of
mu_n the product lies in mu_n, so "equal products" is a combinatorial condition of probability
about n^-2.  This probe enumerates all pencils of degree d on mu_n for each prime p = 1 mod n up
to PMAX, removes those that are pencils over Q(zeta_n), and reports how many of the remaining
accidents have equal products, next to the two first-moment predictions
    naive       (all triples) / p^(d-1)
    equal-prod  (equal-product triples) / p^(d-2).
usage: eqprod.py N D PMAX [PMIN]
Exact integer arithmetic.  Needs depth_probe.py in the same directory.
"""
import sys
import os
from itertools import combinations
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depth_probe import is_prime, element_of_order, locator, char0_pencil


def find_pencils(n, d, p, g):
    pts = [pow(g, i, p) for i in range(n)]
    sets = list(combinations(range(n), d))
    locs = [locator([pts[i] for i in S], p)[:d] for S in sets]
    masks = [sum(1 << i for i in S) for S in sets]
    found = []
    for ia in range(len(sets)):
        La, ma = locs[ia], masks[ia]
        table = {}
        for ib in range(ia + 1, len(sets)):
            if masks[ib] & ma:
                continue
            diff = [(x - y) % p for x, y in zip(locs[ib], La)]
            t = next(k for k in range(d - 1, -1, -1) if diff[k])
            inv = pow(diff[t], -1, p)
            table.setdefault(tuple(x * inv % p for x in diff), []).append(ib)
        for lst in table.values():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    if not masks[lst[i]] & masks[lst[j]]:
                        found.append((sets[ia], sets[lst[i]], sets[lst[j]]))
    return found


def count_equal_product_triples(n, d):
    by = {}
    for S in combinations(range(n), d):
        by.setdefault(sum(S) % n, []).append(sum(1 << i for i in S))
    total = 0
    for lst in by.values():
        for i in range(len(lst)):
            ok = [m for m in lst[i + 1:] if not m & lst[i]]
            for j in range(len(ok)):
                total += sum(1 for m in ok[j + 1:] if not m & ok[j])
    return total


def main(argv):
    if len(argv) < 4 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return
    n, d, pmax = int(argv[1]), int(argv[2]), int(argv[3])
    pmin = int(argv[4]) if len(argv) > 4 else n + 1
    ntr = comb(n, d) * comb(n - d, d) * comb(n - 2 * d, d) // 6
    neq = count_equal_product_triples(n, d)
    print("n=%d d=%d: %d triples, %d with equal products" % (n, d, ntr, neq))
    tot = [0, 0, 0.0, 0.0]
    for p in range(pmin, pmax + 1):
        if p % n != 1 or not is_prime(p):
            continue
        g = element_of_order(n, p)
        acc = [tr for tr in find_pencils(n, d, p, g) if not char0_pencil(tr[0], tr[1], tr[2], n)]
        eq = sum(1 for tr in acc if len({sum(S) % n for S in tr}) == 1)
        pn, pe = ntr / p ** (d - 1), neq / p ** (d - 2)
        tot[0] += len(acc); tot[1] += eq; tot[2] += pn; tot[3] += pe
        print("p=%d: accidents %d, of which equal-product %d; first moments: naive %.1f, "
              "equal-product %.1f" % (p, len(acc), eq, pn, pe))
        sys.stdout.flush()
    print("totals: accidents %d, equal-product %d; first moments: naive %.1f, equal-product %.1f"
          % tuple(tot))


if __name__ == "__main__":
    main(sys.argv)
