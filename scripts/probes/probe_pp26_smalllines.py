#!/usr/bin/env python3
"""Exact affine list intervals and Frobenius leaf checks on 32 roots.

Standard library, integer arithmetic only. The general upper bounds are
proved in PrizeSmallLines.lean; geometric applicability of the sharper
Frobenius bound is proved in pp26-smalllines.md. Optional cubic enumeration
is complete for extending five specified heads, not for arbitrary six heads.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import gcd, comb
import json

N = 32
# (actual budget, c), r=c*2^32+1 and p=30*r+1.
PRIME_CERTIFICATES = ((80, 47), (81, 169), (154, 33), (160, 303),
                      (161, 329), (162, 871), (163, 123), (164, 47), (495, 145))
QUADRATIC_CERTIFICATES = ((157, 1793860831), (158, 1799563501),
                          (159, 1805249431))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Prime:
    """Prime field; primality is checked before construction."""
    def __init__(self, p):
        self.p, self.zero, self.one = p, 0, 1

    def add(self, x, y): return (x+y) % self.p
    def sub(self, x, y): return (x-y) % self.p
    def mul(self, x, y): return x*y % self.p
    def power(self, x, n): return pow(x, n, self.p)
    def inv(self, x): return pow(x, -1, self.p)
    def div(self, x, y): return x*pow(y, -1, self.p) % self.p


class Quadratic:
    """Fp[i], i^2=-1. All callers certify p prime and p=3 mod 4."""
    def __init__(self, p):
        require(p % 4 == 3, 'quadratic modulus must be irreducible')
        self.p = p
        self.zero, self.one = (0, 0), (1, 0)

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def mul(self, x, y):
        p = self.p
        return ((x[0]*y[0] - x[1]*y[1]) % p,
                (x[0]*y[1] + x[1]*y[0]) % p)

    def power(self, x, n):
        require(n >= 0, 'negative power')
        out = self.one
        while n:
            if n & 1:
                out = self.mul(out, x)
            x = self.mul(x, x)
            n //= 2
        return out

    def inv(self, x):
        d = pow((x[0]**2 + x[1]**2) % self.p, -1, self.p)
        return (x[0]*d % self.p, -x[1]*d % self.p)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def root64(self):
        for a in range(1, 1000):
            u = self.power((a, 1), (self.p*self.p-1)//64)
            if self.power(u, 32) == self.neg(self.one):
                require(self.power(u, 64) == self.one, 'wrong root order')
                return u
        raise ArithmeticError('root search exhausted')


def prime_certificate(budget, c):
    r = c*2**32 + 1
    p = 30*r + 1
    require(c % 2 == 1 and r < 2**64, 'bad auxiliary size or 2-part')
    require(pow(3, (r-1)//2, r) == r-1, 'auxiliary order certificate')
    # Every prime divisor s of r has 2^32 | s-1 and hence s > sqrt(r).
    require(pow(2, p-1, p) == 1, 'large prime Fermat certificate')
    require(gcd(pow(2, 30, p)-1, p) == 1, 'large prime order certificate')
    require(r*r > p, 'known factor is not large enough')
    # Since r is prime and p-1=30r, every prime divisor s of p
    # has r | s-1. Thus s > sqrt(p), proving primality.
    require(p % 64 == 31, 'wrong characteristic residue')
    q = p*p
    require(q//2**128 == budget and 2**128 < q < 2**256, 'actual field budget')
    return p, q


def geometric_centres(field, z, coset):
    """Exhaust all 496 secants of each centre; no sample-based maxima."""
    f = field
    xs = [f.mul(coset, f.power(z, j)) for j in range(N)]
    require(len(set(xs)) == N and coset != f.zero, 'domain failure')
    normalized = [f.div(x, coset) for x in xs]
    histograms = []
    certificates = []
    for kind in (2, 3):
        ys = [f.power(x, 2) if kind == 2 else
              f.sub(f.power(x, 2), f.inv(x)) for x in normalized]
        lines = {}
        for i, j in combinations(range(N), 2):
            a = f.div(f.sub(ys[j], ys[i]), f.sub(xs[j], xs[i]))
            b = f.sub(ys[i], f.mul(a, xs[i]))
            if (a, b) not in lines:
                hits = tuple(k for k in range(N)
                             if f.add(f.mul(a, xs[k]), b) == ys[k])
                lines[(a, b)] = hits
        histogram = Counter(map(len, lines.values()))
        expected = {2: 496} if kind == 2 else {2: 31, 3: 155}
        require(dict(histogram) == expected, 'secant histogram changed')
        require(sum(comb(t, 2)*c for t, c in histogram.items()) == 496,
                'secant multiplicity does not partition all pairs')
        if kind == 3:
            triples = {s for s in combinations(range(N), 3) if sum(s) % N == 0}
            require(len(triples) == 155, 'product fiber count')
            require({h for h in lines.values() if len(h) == 3} == triples,
                    'product-one cubic identity failed')
        histograms.append(dict(histogram))
        certificates.append([{'slope': a, 'intercept': b, 'hits': hits}
                             for (a, b), hits in sorted(lines.items())])
    return {'coset': coset, 'histograms': histograms, 'lines': certificates}


def frobenius_check(field, u, expected):
    """Exhaust all possible v: the square equation forces v^64=1.

    This is an independent finite check of the algebraic obstruction, not
    an enumeration of received words. The expected=False case is a
    negative control showing why p=63 mod 64 is excluded.
    """
    f = field
    z = f.power(u, 2)
    roots = [f.power(u, j) for j in range(64)]
    require(len(set(roots)) == 64, 'root64 incomplete')
    survivors = []
    for j in range(1, N):
        r = f.power(z, j)
        candidates = [v for v in roots if f.power(v, 2) == f.neg(r)]
        require(len(candidates) == 2, 'quadratic root count')
        survivors.extend((j, v) for v in candidates
                         if f.power(v, f.p) == f.mul(f.power(r, 15), v))
    require((not survivors) == expected, 'Frobenius residue regression')
    # Verify the precise scalar in the Frobenius transformation of a ratio.
    xs = [f.power(z, j) for j in range(N)]
    for a in range(N):
        for b in range(N):
            if a == b:
                continue
            r = f.div(xs[b], xs[a])
            for j in range(N):
                if j in (a, b):
                    continue
                ratio = f.div(f.sub(xs[j], xs[a]), f.sub(xs[j], xs[b]))
                require(f.power(ratio, f.p) == f.mul(r, ratio),
                        'Frobenius ratio scalar')
    return len(survivors)


def integer_checks():
    require(comb(32, 3) == 32*155, 'triple count')
    caps = {t: 32*(31//(t-1))//t for t in range(2, 9)}
    require(caps[4] == 80 and caps[3] == 160 and caps[2] == 496,
            'local packing arithmetic')
    # High lines of size j cost binom(j,2)-3 beyond the 3-per-line charge.
    for j in range(4, 33):
        require(3*j <= 4*(comb(j, 2)-3), 'high-line charge')
    require((4*496-3*32)//12 == 157, 'ordinary graph bound')
    return caps


def polynomial(indices, xs, p):
    out = [1]
    for j in indices:
        new = [0]*(len(out)+1)
        for k, a in enumerate(out):
            new[k] = (new[k]-xs[j]*a) % p
            new[k+1] = (new[k+1]+a) % p
        out = new
    return tuple(out)


def evaluate(coeffs, x, p):
    y = 0
    for c in reversed(coeffs):
        y = (y*x+c) % p
    return y


def cubic_extension_audit():
    """Exhaust every possible sixth cubic that could raise the score to 64.

    The five fixed heads have maximum-block score 55, on 14 singleton,
    14 double, 3 triple and 1 quadruple sites. A sixth distinct cubic has
    at most 15 pair agreements with them. To add 9 to the score it must
    match a maximal old block on 9 sites, at least 3 of them singleton.
    If it has exactly 3 singleton gains, all 6 other gains must be doubles.
    Four singleton matches or three singleton and one double match therefore
    determine every candidate. A gain-eight witness makes the bound sharp.
    """
    p = (5*2**61 + 1)*2**67 + 1
    require(pow(3, (p-1)//2, p) == p-1 and p < 2**134,
            'budget-five prime certificate')
    require(p//2**128 == 5, 'cubic budget')
    z = pow(3, (p-1)//32, p)
    require(pow(z, 16, p) == p-1, 'cubic domain')
    xs = [pow(z, j, p) for j in range(32)]
    sets = ((0, 1, 16), (3, 17, 31), (4, 17, 20), (12, 17, 28))
    raw = [polynomial(s, xs, p) for s in sets]
    scales = [1] + [evaluate(raw[0], xs[j], p)*pow(evaluate(P, xs[j], p), -1, p) % p
                    for P, j in zip(raw[1:], (9, 7, 15))]
    heads = [(0,)*4]+[tuple(c*a % p for a in P) for c, P in zip(scales, raw)]
    cols = [Counter(evaluate(P, x, p) for P in heads) for x in xs]
    sizes = [max(col.values()) for col in cols]
    require(Counter(sizes) == {1: 14, 2: 14, 3: 3, 4: 1}, 'fixed-head profile')
    singles = [j for j in range(32) if sizes[j] == 1]
    doubles = [j for j in range(32) if sizes[j] == 2]
    values = {j: set(cols[j]) for j in singles}
    values.update({j: {v for v, c in cols[j].items() if c == 2} for j in doubles})
    seen = set(heads)
    histogram = Counter()
    joint = Counter()
    retained = []
    attempts = 0
    bases = list(combinations(singles, 4))
    bases.extend((*triple, j) for triple in combinations(singles, 3) for j in doubles)
    for indices in bases:
        basis = []
        for j in indices:
            other = tuple(k for k in indices if k != j)
            Q = polynomial(other, xs, p)
            inv = pow(evaluate(Q, xs[j], p), -1, p)
            basis.append(tuple(c*inv % p for c in Q))
        for ordinates in product(*(sorted(values[j]) for j in indices)):
            attempts += 1
            P = tuple(sum(ordinates[h]*basis[h][k] for h in range(4)) % p
                      for k in range(4))
            if P in seen:
                continue
            seen.add(P)
            hit = sum(evaluate(P, xs[j], p) in values[j] for j in singles)
            double = sum(evaluate(P, xs[j], p) in values[j] for j in doubles)
            histogram[hit] += 1
            joint[(hit, double)] += 1
            require(hit + 2*double <= 15, 'pair-root budget')
            # Every other possible gain costs at least three pair roots.
            cap = hit + double + min(4, (15-hit-2*double)//3)
            if cap >= 9 or hit >= 5:
                row = [evaluate(P, x, p) for x in xs]
                gain = sum(col.get(v, 0) == s for col, v, s in zip(cols, row, sizes))
                retained.append({'coefficients': P, 'singleton_hits': hit,
                                 'double_hits': double, 'gain': gain})
    require(attempts == comb(14, 4)*5**4 + comb(14, 3)*sum(len(values[j]) for j in doubles)*5**3,
            'incomplete interpolation loops')
    # A candidate occurs once per four-singleton basis and per three-singleton,
    # one-double basis. Each old head has 14 singleton hits; their double
    # hits sum to twice the number of maximal double blocks.
    # This identity independently accounts for every loop.
    require(sum(count*(comb(h, 4) + comb(h, 3)*d) for (h, d), count in joint.items())
            + 5*comb(14, 4) + 2*sum(len(values[j]) for j in doubles)*comb(14, 3) == attempts,
            'interpolation multiplicity identity')
    require(all(rec['gain'] <= 8 for rec in retained), 'six-head extension survives')
    best = max(retained, key=lambda rec: rec['gain'])
    require(best['gain'] == 8, 'no matching lower certificate for score 63')
    all_rows = [[evaluate(P, x, p) for x in xs] for P in heads + [best['coefficients']]]
    centre = []
    for j in range(32):
        col = Counter(row[j] for row in all_rows)
        centre.append(min(col, key=lambda v: (-col[v], v)))
    supports = [[j for j in range(32) if row[j] == centre[j]] for row in all_rows]
    require(sum(map(len, supports)) == 63, 'direct lower score certificate')
    require(len(set(tuple(row) for row in all_rows)) == 6, 'duplicate score witness')
    return {'prime': p, 'root': z, 'attempts': attempts,
            'double_value_count': sum(len(values[j]) for j in doubles),
            'distinct_new_cubics': len(seen)-5, 'singleton_histogram': dict(histogram),
            'joint_histogram': [[h, d, count] for (h, d), count in sorted(joint.items())],
            'five_hit_candidates': retained,
            'retained_gain_histogram': dict(Counter(rec['gain'] for rec in retained)),
            'maximum_six_head_score': 63, 'maximizer': best,
            'maximizing_centre': centre, 'maximizing_supports': supports}



def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--audit-cubic-extension', action='store_true')
    parser.add_argument('--certificate')
    args = parser.parse_args()
    result = {'local_caps': integer_checks(), 'fields': [], 'prime_fields': []}
    for budget, c in PRIME_CERTIFICATES:
        p = (budget*2**58+c)*2**70+1
        require(c % 2 == 1 and p < 2**140, 'prime certificate size')
        require(pow(3, (p-1)//2, p) == p-1, 'prime 2-part certificate')
        require(p//2**128 == budget and p < 2**256, 'prime field budget')
        f = Prime(p)
        z = pow(3, (p-1)//32, p)
        require(pow(z, 16, p) == p-1, 'prime root order')
        centres = [geometric_centres(f, z, coset) for coset in (1, 7)]
        result['prime_fields'].append({'budget': budget, 'p': p, 'root32': z,
                                      'centres': centres})
        print('PRIME FIELD', budget, p, 'PASS', flush=True)
    for budget, c in QUADRATIC_CERTIFICATES:
        p, q = prime_certificate(budget, c)
        f = Quadratic(p)
        u = f.root64()
        z = f.power(u, 2)
        require(frobenius_check(f, u, True) == 0, 'unexpected leaf candidates')
        fields = [geometric_centres(f, z, coset) for coset in ((1, 0), (7, 3))]
        result['fields'].append({'budget': budget, 'p': p, 'q': q,
                                 'root32': z, 'root64': u, 'centres': fields})
        print('FIELD', budget, 'p =', p, 'q =', q, 'PASS', flush=True)
    # Trial division is complete for these small control primes.
    for p, expected in ((31, True), (223, True), (127, False)):
        require(all(p % d for d in range(2, p) if d*d <= p), 'control not prime')
        f = Quadratic(p)
        count = frobenius_check(f, f.root64(), expected)
        print('CONTROL', p, 'survivors =', count, flush=True)
    if args.audit_cubic_extension:
        result['cubic_extension'] = cubic_extension_audit()
        print('CUBIC', {k: v for k, v in result['cubic_extension'].items()
                        if k not in ('five_hit_candidates', 'maximizing_centre', 'maximizing_supports')}, flush=True)
    if args.certificate:
        with open(args.certificate, 'w', encoding='utf-8') as out:
            json.dump(result, out, indent=2)
            out.write('\n')
    print('PASS: affine intervals and exact certificates; scope in pp26-smalllines.md.')


if __name__ == '__main__':
    main()
