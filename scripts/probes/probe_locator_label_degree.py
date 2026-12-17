#!/usr/bin/env python3
"""Exact F_p[z] elimination on interpolation charts versus direct A-site interpolation.

See docs/research/proximity-gap/locator-label-degree.md for why the chart quotient
annihilators suffice even when several decoding points coincide. No external packages.
"""
from collections import Counter, defaultdict
import argparse
from itertools import combinations
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

P1 = 2**30 * (2**128 + 192) + 1
P2 = 2**30 * (2**129 + 13) + 1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
FIELDS = {"17": 17, "97": 97, "65537": 65537, "P1": P1, "P2": P2, "BLS": BLS}


def domain(n, p):
    for a in range(2, p):
        g = pow(a, (p-1)//n, p)
        if pow(g, n//2, p) == p-1:
            return [pow(g, j, p) for j in range(n)]
    raise ValueError("no root")


def polynomial(roots, p):
    coeff = [1]
    for x in roots:
        coeff = [(a - x*b) % p for a, b in zip([0]+coeff, coeff+[0])]
    return coeff


def evaluate(coeff, x, p):
    out = 0
    for a in reversed(coeff):
        out = (out*x+a) % p
    return out


def rank(rows, p):
    basis = {}
    for row in rows:
        for i in range(len(row)):
            x = row[i]
            if x == 0:
                continue
            if i not in basis:
                inv = pow(x, -1, p)
                basis[i] = [v*inv % p for v in row]
                break
            row = [(v-x*w) % p for v, w in zip(row, basis[i])]
    return len(basis)


def direct(xs, u, v, k, hits, p):
    """Test every marked support via the full dual shortened RS checks."""
    labels = Counter()
    for S in combinations(range(len(xs)), hits):
        weights = [pow(prod(xs[i]-xs[j] for j in S if i != j), -1, p) for i in S]
        z = None
        for _ in range(hits-k):
            a = sum(w*u[i] for w, i in zip(weights, S)) % p
            b = sum(w*v[i] for w, i in zip(weights, S)) % p
            if b and z is None:
                z = -a*pow(b, -1, p) % p
            if (a + (z or 0)*b) % p:
                break
            weights = [w*xs[i] % p for w, i in zip(weights, S)]
        else:
            if z is not None:
                labels[z] += 1
    return labels


def interpolate(xs, word, T, p):
    out = [0]*len(T)
    for i in T:
        cof = polynomial((xs[j] for j in T if i != j), p)
        scale = word[i]*pow(evaluate(cof, xs[i], p), -1, p)
        out = [(x+scale*y) % p for x, y in zip(out, cof)]
    return out


def chart(xs, u, v, a, b, hits, p):
    """Eliminate each linear row (u-a+z(v-b)) times evaluation at that site.

    Constant nonzero rows are killed. Coincident linear factors give one block.
    A block survives precisely when fewer than dim V evaluations kill it.
    """
    slopes = defaultdict(list)
    common = []
    for i, x in enumerate(xs):
        c = (u[i]-evaluate(a, x, p)) % p
        d = (v[i]-evaluate(b, x, p)) % p
        if d:
            slopes[-c*pow(d, -1, p) % p].append(i)
        elif not c:
            common.append(i)
    for z, ids in slopes.items():
        if len(common)+len(ids) >= hits:
            yield z, common, ids


def eliminate(xs, u, v, k, hits, p):
    n = len(xs)
    # Compute the original locator checks in the monomial basis of V.
    weights = [pow(prod(x-y for y in xs if x != y), -1, p) for x in xs]
    moments = [sum(w*y*pow(x, j, p) for w, y, x in zip(weights, v, xs)) % p
               for j in range(n-k)]
    marks, incidence = {}, Counter()
    for T in combinations(range(n), k):
        a, b = (interpolate(xs, row, T, p) for row in (u, v))
        for z, common, group in chart(xs, u, v, a, b, hits, p):
            # Keep the anchors and one genuinely discrepant site even at extra hits.
            S = set(T) | {group[0]}
            S.update(sorted((set(common) | set(group)) - S)[:hits-len(S)])
            loc = polynomial((x for i, x in enumerate(xs) if i not in S), p)
            assert len(S) == hits and len(loc) == n-hits+1
            assert any(sum(w*m for w, m in zip(loc, moments[j:])) % p
                       for j in range(hits-k))
            f = [(x+z*y) % p for x, y in zip(a, b)]
            assert all((evaluate(f, xs[i], p)-u[i]-z*v[i]) % p == 0 for i in S)
            marks.setdefault(z, ([1, z]+f, loc))
            incidence[z] += 1
    # Every k-subset of a nonjoint A-mark keeps its label on its own chart.
    assert all(count >= comb(hits, k) for count in incidence.values())
    ceiling = sum(incidence.values()) // comb(hits, k)
    if marks:
        r = rank((row for row, _ in marks.values()), p)-1
        s = rank((row for _, row in marks.values()), p)-1
        assert len(marks) <= comb(r+s, r)
    else:
        r = s = 0
    return polynomial(sorted(marks), p), (r, s, comb(r+s, r)), ceiling


def cubic(xs, p):
    """Two outside decoders from sixteen-cubic-double-extra.md, affine chart chosen later."""
    c, d = xs[2], xs[9]
    def A(x):
        return (x-xs[7])*(x-xs[1]) % p
    def B(x):
        return (x-xs[15])*(x-xs[6]) % p
    det = (c-d)*A(c)*A(d) % p
    s, t = B(c)*A(d) % p, B(d)*A(c) % p
    owners = [0, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0]
    u, v = [], []
    for i, x in enumerate(xs):
        a, b = A(x)*s*(x-d), A(x)*t*(x-c)
        pair = [(0, 0), (a-b, c*a-d*b), (det*B(x), det*x*B(x))][owners[i]]
        u.append(pair[0] % p)
        v.append(pair[1] % p)
    eqs = []
    for S in [[2, 3, 11, 12, 13, 14, 15], [5, 6, 9, 10, 11, 12, 13]]:
        a, b = (interpolate(xs, row, S[:4], p) for row in (u, v))
        i = S[4]
        l = (v[i]-evaluate(b, xs[i], p)) % p
        m = (evaluate(a, xs[i], p)-u[i]) % p
        eqs.append((l, m, (l*evaluate(a, xs[0], p)+m*evaluate(b, xs[0], p)) % p))
    (a, b, f), (c, d, g) = eqs
    inv = pow(a*d-b*c, -1, p)
    u[0], v[0] = (f*d-b*g)*inv % p, (a*g-c*f)*inv % p
    # Explicitly avoid any projective label at infinity in this specialization.
    for shift in range(p):
        w = [(y+shift*x) % p for x, y in zip(u, v)]
        for T in combinations(range(16), 4):
            b = interpolate(xs, w, T, p)
            if sum(evaluate(b, x, p) == y for x, y in zip(xs, w)) >= 8:
                break
        else:
            return u, w
    raise ValueError("no chart")


def check(name, xs, u, v, k, hits, p):
    counts = direct(xs, u, v, k, hits, p)
    gen, dims, double_count = eliminate(xs, u, v, k, hits, p)
    assert gen == polynomial(counts, p) and len(gen) == len(counts)+1
    assert len(counts) <= double_count
    histogram = dict(sorted(Counter(counts.values()).items()))
    print(name, "degree", len(counts), "multiplicity", histogram,
          "(r,s,baseline)", dims, "chart bound", double_count, flush=True)
    return counts


def check_blocks(xs, p):
    """k=2. Check each base contraction and the one-step lift at y=x², z=0."""
    e = len(xs)-3
    def block(d, sites, lift=False):
        width = (d+1)*(e+1)
        for j in range(d):
            for x in sites:
                row = [0]*width
                for a in range(e+1):
                    row[j*(e+1)+a] = pow(x, a, p)
                    row[(j+1)*(e+1)+a] = pow(x, a+1, p)
                if lift:
                    prev = [0]*(d*(e+1))
                    for a in range(e+1):
                        prev[j*(e+1)+a] = -pow(x, a+2, p) % p
                    row = prev+row
                yield row
    projected = []
    for d in range(e+2):
        width = (d+1)*(e+1)
        assert width-rank(block(d, xs[:-1]), p) == e+1-d
        if d <= e:
            new = (d+2)*(e+1)
            rows = [row+[0]*new for row in block(d, xs)]
            lifted = width + new - rank(rows+list(block(d+1, xs, True)), p)
            projected.append(lifted-(new-rank(block(d+1, xs), p)))
    return projected


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    for field, p in FIELDS.items():
        for n in (8, 16):
            xs = domain(n, p)
            tag = f"{field}/{n}"
            if n == 8:
                print(tag, "one-step", check_blocks(xs, p))
            zero = [0]*n
            v = [0]*3 + [1]*(n-3)
            assert set(check(tag+"/persistent", xs, zero, v, 2, 3, p)) == {0}
            u = [x*x % p for x in xs]
            assert not check(tag+"/empty", xs, u, zero, 2, 3, p)
            v = [x**3 % p for x in xs]
            counts = check(tag+"/triples", xs, u, v, 2, 3, p)
            expected = Counter(-pow(t, -1, p) % p for S in combinations(xs, 3)
                               if (t := sum(S) % p))
            assert counts == expected
            if n == 8:
                assert Counter(counts.values()) == ({3: 8, 4: 8} if p == 17 else {1: 32, 3: 8})
            # A fixed head with A-1 common sites attains e+1.
            hits = n//2
            u = [0]*(hits-1)+xs[hits-1:]
            v = [0]*(hits-1)+[1]*(n-hits+1)
            roots = {z for z, _, _ in chart(xs, u, v, [0], [0], hits, p)}
            assert len(roots) == n-hits+1
            if n == 16 and p > 113:
                counts = check(tag+"/cubic", xs, *cubic(xs, p), 4, 8, p)
                assert len(counts) >= 29


if __name__ == "__main__":
    main()
