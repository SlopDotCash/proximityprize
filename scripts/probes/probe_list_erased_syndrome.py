"""Reconstruct projective syndromes using only distinct unlabeled observations.

Binary forms have ascending coefficients in X, with their full homogeneous
degrees retained. All linear algebra uses exact prime-field arithmetic.
"""

from itertools import combinations
from random import Random


def check(ok):
    if not ok:
        raise AssertionError("erasure or recovery check failed")


def normalize(v, p):
    lead = next(a for a in v if a % p)
    return tuple(a*pow(lead, -1, p) % p for a in v)


def put(basis, row, p):
    while row:
        i = min(row)
        if i not in basis:
            inv = pow(row[i], -1, p)
            basis[i] = {k: a*inv % p for k, a in row.items()}
            return
        s = row[i]
        for k, a in basis[i].items():
            term = (row.get(k, 0)-s*a) % p
            if term:
                row[k] = term
            else:
                row.pop(k, None)


def free(basis, n, p):
    for j in range(n):
        if j not in basis:
            v = [0]*n
            v[j] = 1
            for i in sorted(basis, reverse=True):
                v[i] = -sum(a*v[k] for k, a in basis[i].items()) % p
            yield tuple(v)


def kernel(rows, n, p):
    basis = {}
    for row in rows:
        put(basis, {i: a for i, a in enumerate(row) if a}, p)
    return list(free(basis, n, p))


def locator(sites, p):
    coeff = [1]
    for x in sites:
        coeff = [(a-b*x) % p for a, b in zip([0]+coeff, coeff+[0])]
    return tuple(coeff)


def product(a, b, p):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] = (result[i+j]+x*y) % p
    return tuple(result)


def shifted(a, degree):
    for i in range(degree+2-len(a)):
        yield (0,)*i+tuple(a)+(0,)*(degree+1-i-len(a))


def evaluate(q, x, p):
    v = 0
    for c in reversed(q):
        v = (v*x+c) % p
    return v


def order(q, x, p):
    v = 0
    while evaluate(q, x, p) == 0:
        rev = []
        for a in reversed(q[1:]):
            rev.append((a+x*(rev[-1] if rev else 0)) % p)
        q = rev[::-1]
        v += 1
    return v


def shortest(h, p):
    for j in range(len(h)+1):
        null = kernel((h[i:i+j+1] for i in range(len(h)-j)), j+1, p)
        if null:
            return normalize(null[0], p)
    raise AssertionError("no annihilator")


def observe(grid, h, c, p):
    qs = set()
    for deleted in combinations(grid, c):
        ell = locator(deleted, p)
        sub = [sum(a*b for a, b in zip(ell, h[i:])) % p for i in range(len(h)-c)]
        qs.add(shortest(sub, p))
    return sorted(qs)


def relations(qs, d, p):
    """All coefficient rows with at most three terms of common degree d+1."""
    for indices in combinations(range(len(qs)), min(3, len(qs))):
        ids, terms = [], []
        for i in indices:
            for power, form in enumerate(shifted(qs[i], d+1)):
                ids.append((i, power))
                terms.append(form)
        for relation in kernel(zip(*terms), len(terms), p):
            yield [(i, power, a) for (i, power), a in zip(ids, relation) if a]


def recover(grid, k, c, qs, p):
    """The input contains neither h, the deletion sets nor multiplicities."""
    n = len(grid)
    d = (n-k-c)//2
    m = n-k-1
    size = len(qs)
    ranks = {x: {} for x in grid}
    for rel in relations(qs, d, p):
        for x, basis in ranks.items():
            if len(basis) == size-2:
                continue
            row = {}
            for i, power, a in rel:
                row[i] = (row.get(i, 0)+a*pow(x, power, p)) % p
            put(basis, {i: a for i, a in row.items() if a}, p)
        if all(len(b) == size-2 for b in ranks.values()):
            break
    coords = {}
    for x, basis in ranks.items():
        check(len(basis) == size-2)
        coords[x] = list(zip(*free(basis, size, p)))

    def edge(x, i, j):
        (a, b), (u, v) = coords[x][i], coords[x][j]
        return (a*v-b*u) % p != 0

    for i, j in combinations(range(size), 2):
        count = sum(edge(x, i, j) for x in grid)
        check(not count or count >= c+1+(d+1-len(qs[i]))+(d+1-len(qs[j])))

    single, rich = [], []
    pending = set(range(size))
    while pending:
        i = min(pending)
        group = [j for j in pending if all(not edge(x, i, j) for x in grid)]
        pending.difference_update(group)
        if len(group) == 1:
            single.append(i)
        else:
            rich.append(group)
    removed = [set() for _ in qs]
    majorities = 0
    for x in grid:
        anchor = None
        for group in rich:
            values = {i: order(qs[i], x, p) for i in group}
            max_order = max(values.values())
            if max_order == 0:
                anchor = group[0]
            for i, valuation in values.items():
                if valuation < max_order:
                    removed[i].add(x)
        if anchor is None:
            majorities += 1
        for i in single:
            if anchor is not None:
                pole = edge(x, i, anchor)
            else:
                pole = 2*sum(edge(x, i, j) for j in single) > len(single)
            if pole:
                removed[i].add(x)
    rows = []
    for q, sites in zip(qs, removed):
        form = product(q, locator(sites, p), p)
        check(d+1 <= len(form)-1 <= d+c)
        rows.extend(shifted(form, m))
    answer, = kernel(rows, m+1, p)
    return normalize(answer, p), len(rich), majorities


def run(name, grid, k, c, h, p):
    d = (len(grid)-k-c)//2
    check(d > 2*c and 2*d+c == len(h) == len(grid)-k)
    check(len(shortest(h, p)) >= d+2)
    qs = observe(grid, h, c, p)
    answer, rich, majorities = recover(grid, k, c, qs, p)
    check(answer == normalize(h, p))
    top = [q for q in qs if len(q) == d+1]
    if len(top) < len(qs):
        check(recover(grid, k, c, top, p)[0] == answer)
    print(f"{name}: {len(qs)} distinct forms, {len(top)} retained, "
          f"degrees {sorted({len(q)-1 for q in qs})}, "
          f"rich classes={rich}, sites using majority={majorities}")


if __name__ == "__main__":
    run("order eight", [pow(2, i, 17) for i in range(8)], 1, 1, [0]*3+[1]+[0]*3, 17)
    p, grid = 101, list(range(13))
    rng = Random(436)
    run("single deletion", grid[:9], 2, 1, [rng.randrange(p) for _ in range(7)], p)
    run("two deletions", grid, 1, 2, [rng.randrange(p) for _ in range(12)], p)
    a = locator(grid[:6], p)
    b = (1,)+(0,)*7
    dual, = kernel(list(shifted(a, 11))+list(shifted(b, 11)), 12, p)
    run("degree drops", grid, 1, 2, dual, p)
    run("whole field", grid, 1, 2, [0]*5+[1]+[0]*6, 13)
    # At a=d=5, two distinct functionals have precisely the same observations.
    first = [0]*7+[1]+[0]*4
    second = [0]*7+[1, -1, 1, -1, 1]
    check(normalize(first, p) != normalize(second, p))
    check(observe(grid, first, 2, p) == observe(grid, second, 2, p) == [(1, 0, 0, 0, 0, 0)])
    print("Distinct degree-five parents have identical observed sets at the excluded boundary")
