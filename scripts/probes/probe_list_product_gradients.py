"""Check the squarefree-product and derivative formulas over prime fields.

All linear algebra uses residues modulo p. The separate comparison counts
messages by interpolating k-site subsets, including messages with extra hits.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


@lru_cache(None)
def monomials(m, d):
    if m == 1:
        return [(d,)]
    return [(a,)+b for a in range(d+1) for b in monomials(m-1, d-a)]


def reduce_row(row, basis, p):
    while row:
        k = max(row)
        if k not in basis:
            break
        c = row[k]
        for a, t in basis[k].items():
            v = (row.get(a, 0)-c*t) % p
            if v:
                row[a] = v
            else:
                row.pop(a, None)
    return row


def insert(row, basis, p):
    if reduce_row(row, basis, p):
        pivot = max(row)
        inv = pow(row[pivot], -1, p)
        basis[pivot] = {k: c*inv % p for k, c in row.items()}


def multiply(poly, form, p):
    out = Counter()
    for a, c in poly.items():
        for i, x in enumerate(form):
            if x:
                b = a[:i]+(a[i]+1,)+a[i+1:]
                out[b] = (out[b]+c*x) % p
    return {a: v for a, v in out.items() if v}


def span_products(forms, degree, p):
    basis = {}
    for chosen in combinations(forms, degree):
        poly = {(0,)*len(forms[0]): 1}
        for form in chosen:
            poly = multiply(poly, form, p)
        insert(poly, basis, p)
    return basis


def gradient_kernel(forms, degree, p, current, prev, full):
    """Dimension of the kernel on the quotient using an augmented rank."""
    m = len(forms[0])
    variables = range(0 if full else 1, m)
    basis = {}
    for i in variables:
        for rel in prev.values():
            insert({(i, b): c for b, c in rel.items()}, basis, p)
    target = len(basis)
    for a in monomials(m, degree):
        if a not in current:
            insert({(i, a[:i]+(a[i]-1,)+a[i+1:]): a[i]
                    for i in variables if a[i]}, basis, p)
    return len(monomials(m, degree))-len(current)-(len(basis)-target)


def colon_test(p, forms, degree, products, points, r):
    """Compute the colon rank by multiplication and compare to evaluations."""
    m = len(forms[0])
    g = Counter()
    for chosen in combinations(forms, degree-1):
        poly = {(0,)*m: 1}
        for form in chosen:
            poly = multiply(poly, form, p)
        g.update(poly)

    def shift(a, f):
        return {tuple(i+j for i, j in zip(a, b)): c % p for b, c in f.items() if c % p}

    basis = {}
    for a in monomials(m, r-1):
        for f in products.values():
            insert(shift(a, f), basis, p)
    start = len(basis)
    direct_rank = {}
    for a in monomials(m, r):
        insert(shift(a, g), basis, p)
        column = {}
        for i, x in enumerate(points):
            v = 1
            for y, d in zip(x, a):
                v = v*pow(y, d, p) % p
            if v:
                column[i] = v
        insert(column, direct_rank, p)
    if len(basis)-start != len(direct_rank):
        raise AssertionError((degree, r, len(basis)-start, len(direct_rank)))


def direct(p, sites, w, k):
    found = {}
    for xs in combinations(sites, k):
        coeff = [0]*k
        for i in xs:
            term = [w[i]]
            for j in xs:
                if i != j:
                    inv = pow(i-j, -1, p)
                    term = [(a-b*j)*inv % p for a, b in zip([0]+term, term+[0])]
            coeff = [(c+t) % p for c, t in zip(coeff, term)]
        hits = frozenset(x for x in sites
                         if (sum(y*x**j for j, y in enumerate(coeff))-w[x]) % p == 0)
        found[hits] = (1, *coeff)
    return found


def one(p, sites, w, k):
    n = len(sites)
    found = direct(p, sites, w, k)
    sizes = Counter(map(len, found))
    forms = [tuple([w[x]] + [-pow(x, j, p) % p for j in range(k)]) for x in sites]
    previous = span_products(forms, 0, p)
    for degree in range(1, n-k+2):
        current = span_products(forms, degree, p)
        t = n-degree+1
        actual = (len(monomials(k+1, degree))-len(current),
                  gradient_kernel(forms, degree, p, current, previous, False),
                  gradient_kernel(forms, degree, p, current, previous, True))
        expected = (sum(comb(k+h-t, k)*v for h, v in sizes.items() if h >= t),
                    sum(v for h, v in sizes.items() if h >= t), sizes[t])
        if expected != actual:
            raise AssertionError((p, w, degree, actual, expected))
        points = [f for hits, f in found.items() if len(hits) >= t]
        for r in (1, 2):
            colon_test(p, forms, degree, current, points, r)
        previous = current
    return max(sizes)


def replay(p, sites, k, words):
    stats = Counter()
    for w in words:
        stats[one(p, sites, dict(zip(sites, w)), k)] += 1
    print(f"F_{p}, n={len(sites)}, k={k}: {sum(stats.values())} words, "
          f"all {len(sites)-k+1} levels, maximum hit distribution", sorted(stats.items()))


if __name__ == "__main__":
    replay(7, list(range(6)), 2, ((0, 0)+v for v in product(range(7), repeat=4)))
    rng = Random(436)
    sites = [pow(2, i, 17) for i in range(8)]
    replay(17, sites, 3, [tuple([0]*8), tuple(x**4 % 17 for x in sites)] +
           [tuple(rng.randrange(17) for _ in sites) for _ in range(40)])
