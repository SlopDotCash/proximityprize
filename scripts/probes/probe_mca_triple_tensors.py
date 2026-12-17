"""Reconstruct triple tensors and test removal of a source on a BLS grid."""
from itertools import combinations, product

from probe_mca_fiber_defects import BLOCKS, D, GRID, LABELS, P, check_placement, dd, rank
from probe_padded_deep_mca import check


def test(a, b, c, z):
    check_placement(a, b, c, z)
    markers = (a, b, c)
    # Each row gives one message in the basis H_a,H_b,H_c.
    t = pow(2, -1, P)
    g = [(0, 0, 0), (0, 0, 0), (0, 0, 1), (-3*t, 0, 3*t), (0, -3, 3)]
    norm = [pow(dd(s, z), -1, P) for s in markers]

    def value(w, x):
        return sum(q*u*dd(s, x) for q, u, s in zip(w, norm, markers)) % P

    # Recover full masks from two beneficiaries per site.
    edges, active, tensors, tests = set(), set(), [], []
    for j, block in enumerate(BLOCKS):
        for x in block:
            known = ({0, 2, 3}, {1, 2, 4}, {0, 1, 2}, {3, 4})[j]
            known -= {i for i, s in enumerate(markers) if x == s}
            u, v = sorted(known)[:2]
            intercept = value(g[u], x)
            slope = (value(g[v], x)-intercept) * pow(v-u, -1, P) % P
            hits = [i for i in LABELS if (value(g[i], x)-intercept-(i-u)*slope) % P == 0]
            for i, k, l in combinations(hits, 3):
                coeff = [0]*5
                coeff[i], coeff[k], coeff[l] = k-l, l-i, i-k
                w = [sum(m*q for m, q in zip(coeff, col)) % P for col in zip(*g)]
                check(value(w, x) == 0, "triple at the source")
                if any(w):
                    active.add(x)
                edges.update((x, y) for y in block if value(w, y))
                tensors.append([(q*pow(x, s, P)) % P for q in w for s in range(D)])
                if x != z:
                    tests.append([q*pow(x, D*s, P) % P for q in coeff[2:] for s in (0, 1)])

    check(rank(tensors) == 3*D-1, "hyperplane rank")
    check(len(active) == 10, "active sources")
    check({y for _, y in edges} == set(markers) | (set(BLOCKS[3])-{z}), "all targets")
    check({y for x, y in edges if x != z} == set(markers), "regular targets")
    check(rank([row[::2] for row in tests]) == 3, "no admissible constant")
    R = 6-rank(tests)
    check(R == len(markers), "one exceptional source attains the coefficient bound")
    # Clearing the three targets expresses the messages through a basis
    # of admissible tuples with independent coefficient polynomials.
    for s, u, col in zip(markers, norm, zip(*g)):
        vec = [q*w % P for q in col[2:] for w in (-pow(s, D, P), 1)]
        check(all(sum(m*q for m, q in zip(row, vec)) % P == 0 for row in tests),
              "admissibility at each individual source")
        for x in GRID:
            check(((x-s)*dd(s, x)*u - (pow(x, D, P)-pow(s, D, P))*u) % P == 0,
                  "cleared coefficient identity")
    return len(edges)


def main():
    counts = [test(*sites) for sites in product(*BLOCKS)]
    print(f"{len(counts)} placements, ranks 11/12 and 3, edge counts {sorted(set(counts))}")
    n, d = 2**30, 2**22
    for j in (4*d+2451, 4*d+2452):
        for b, cap in ((0, 1), (1, 62), (2450, 149451), (67000, 4154001)):
            R = (n-2*j)//(j-b)
            check(1+b*R == cap < d, "BLS small-target branch")
        print(f"J = {j}, all four source budgets passed")


if __name__ == "__main__":
    main()
