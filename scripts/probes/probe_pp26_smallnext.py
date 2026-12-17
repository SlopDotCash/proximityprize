#!/usr/bin/env python3
"""Exact adjacent list thresholds for affine messages on thirty-two roots.

Standard library only, exact integers only, no external certificates or imports.
The algebraic completeness proof is in pp26-smallnext.md. No search result is
used as an upper bound: the upper certificates are pair-count inequalities.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0
from collections import Counter, defaultdict
from itertools import combinations
from argparse import ArgumentParser
import json

N = 32
# (number of words, minimum agreements, distinct parameter exponents).
CASES = (
    (4, 9, (0, 1, 2, 4)),
    (5, 8, (0, 1, 2, 4, 7)),
    (8, 7, (0, 1, 2, 4, 7, 13, 17, 25)),
)
# p = (B*2^61+c)*2^67+1, with a^((p-1)/2) = -1 modulo p.
PRIME_DATA = ((4, 33, 3), (5, 1, 3), (6, 545, 3), (7, 75, 3))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def allocate(labels, target):
    """One pair for each product, then put deficits on unused sites.

    All choices are deterministic. This is construction, not optimization.
    """
    bins = defaultdict(list)
    for i, k in combinations(range(len(labels)), 2):
        bins[(labels[i] + labels[k]) % N].append((i, k))
    blocks = {j: pairs[0] for j, pairs in bins.items()}
    counts = Counter(i for block in blocks.values() for i in block)
    free = iter(sorted(set(range(N)) - set(blocks)))
    for i in range(len(labels)):
        for _ in range(max(0, target - counts[i])):
            j = next(free)
            blocks[j] = (i,)
    for j in free:
        blocks[j] = (0,)
    return tuple(blocks[j] for j in range(N)), len(bins)


def check_pattern(size, target, labels):
    require(len(labels) == size == len(set(labels)), 'noninjective parameters')
    require(all(0 <= e < N for e in labels), 'parameter out of range')
    blocks, products = allocate(labels, target)
    hits = tuple(tuple(j for j, block in enumerate(blocks) if i in block)
                 for i in range(size))
    for j, block in enumerate(blocks):
        require(len(block) in (1, 2), 'invalid block')
        if len(block) == 2:
            i, k = block
            require((labels[i] + labels[k]) % N == j, 'wrong pair product')
        # The prescribed block is the entire equality class of its owner.
        owner = block[0]
        predicted = tuple(i for i in range(size)
                          if i == owner or (labels[i] + labels[owner]) % N == j)
        require(predicted == block, 'extra or missing predicted equality')
    require(all(len(h) >= target for h in hits), 'insufficient agreements')
    require(products == {4: 6, 5: 10, 8: 26}[size], 'product count regression')
    require([len(h) for h in hits] == {4: [11, 9, 9, 9],
            5: [10, 8, 8, 8, 8], 8: [9, 7, 7, 7, 7, 7, 7, 7]}[size],
            'hit count regression')
    return {'words': size, 'target': target, 'labels': labels,
            'blocks': blocks, 'hits': hits, 'distinct_products': products}


def check_prime(budget, c, witness):
    p = (budget * 2**61 + c) * 2**67 + 1
    require(c % 2 == 1, 'wrong exact 2-adic valuation')
    require((p - 1) % 2**67 == 0 and (p - 1) % 2**68 != 0,
            'wrong 2-part')
    require(pow(witness, (p - 1) // 2, p) == p - 1,
            'deterministic prime certificate failed')
    # Any prime divisor r then has 2^67 dividing r-1, so r > sqrt(p).
    require((2**67)**2 > p, 'order certificate does not force primality')
    require(p // 2**128 == budget and 2**128 < p < 2**256,
            'wrong prize field range or actual budget')
    z = pow(witness, (p - 1) // N, p)
    require(pow(z, 16, p) == p - 1 and pow(z, 32, p) == 1,
            'root does not have exact order thirty-two')
    return p, z


def specialize(pattern, p, z, coset=1):
    labels = pattern['labels']
    parameters = [pow(z, e, p) for e in labels]
    sites = [coset * pow(z, j, p) % p for j in range(N)]
    require(coset % p != 0 and len(set(sites)) == N, 'invalid coset')
    # l_a(X/coset) transports the same construction to the coset.
    coefficients = [(a, pow(a * coset % p, -1, p)) for a in parameters]
    require(len(set(coefficients)) == pattern['words'], 'repeated polynomial')
    rows = [tuple((a + b * x) % p for x in sites) for a, b in coefficients]
    require(len(set(rows)) == pattern['words'], 'repeated evaluation word')
    center = [rows[block[0]][j] for j, block in enumerate(pattern['blocks'])]
    actual_hits = tuple(tuple(j for j in range(N) if row[j] == center[j])
                        for row in rows)
    require(actual_hits == pattern['hits'], 'specialized exact supports changed')
    for i, k in combinations(range(len(rows)), 2):
        collision = [j for j in range(N) if rows[i][j] == rows[k][j]]
        require(collision == [(labels[i] + labels[k]) % N],
                'line intersection formula failed')
    return {'coefficients': coefficients, 'center': center, 'hits': actual_hits}


def upper_certificates():
    # M candidate words, t selected hits each: M*t <= n + choose(M,2).
    for m, t in ((4, 10), (5, 9), (6, 8)):
        for multiplicity in range(m + 1):
            require(multiplicity <= 1 + multiplicity * (multiplicity - 1) // 2,
                    'local pair-count inequality failed')
        cap = N + m * (m - 1) // 2
        require(m * t > cap, 'upper certificate does not contradict a list')
        print('UPPER', m, 'words at', t, 'hits require', m * t, '>', cap)


def audit_cubic_center(p, z):
    """Exhaust the cubics at the previous eleven-hit centre in one exact field.

    Every cubic with at least four hits occurs in this enumeration. This
    gives a fixed-centre result only, never an unrestricted list upper bound.
    """
    supports = ((0, 1, 16), (3, 17, 31), (4, 17, 20), (12, 17, 28))
    anchors = (9, 7, 15)
    owners = (0, 0, 4, 0, 0, 2, 4, 1, 4, 1, 4, 3, 0, 3, 3, 1,
              0, 0, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 0, 1, 0, 0)
    xs = [pow(z, j, p) for j in range(N)]

    def evaluate(coeffs, x):
        out = 0
        for c in reversed(coeffs):
            out = (out * x + c) % p
        return out

    def vanisher(indices):
        coeffs = [1]
        for j in indices:
            out = [0] * (len(coeffs) + 1)
            for i, c in enumerate(coeffs):
                out[i] = (out[i] - xs[j] * c) % p
                out[i + 1] = (out[i + 1] + c) % p
            coeffs = out
        return coeffs

    polys = [vanisher(s) for s in supports]
    scales = [1] + [evaluate(polys[0], xs[t]) *
                     pow(evaluate(polys[i + 1], xs[t]), -1, p) % p
                     for i, t in enumerate(anchors)]
    coeffs = [(0,) * 4] + [tuple(c * a % p for a in f)
                           for c, f in zip(scales, polys)]
    rows = [tuple(evaluate(f, x) for x in xs) for f in coeffs]
    center = [rows[owners[j]][j] for j in range(N)]
    require(len(set(coeffs)) == 5, 'repeated cubic in old centre')
    require(all(sum(v == y for v, y in zip(row, center)) == 11 for row in rows),
            'previous cubic support certificate failed')
    seen = set()
    histogram = Counter()
    rich = set()
    subsets = 0
    for subset in combinations(range(N), 4):
        candidate = [0] * 4
        for j in subset:
            others = tuple(k for k in subset if k != j)
            basis = vanisher(others)
            den = evaluate(basis, xs[j])
            scale = center[j] * pow(den, -1, p) % p
            for i, a in enumerate(basis):
                candidate[i] = (candidate[i] + scale * a) % p
        subsets += 1
        candidate = tuple(candidate)
        if candidate in seen:
            continue
        seen.add(candidate)
        hits = sum(evaluate(candidate, x) == y for x, y in zip(xs, center))
        require(hits >= 4, 'interpolation failed')
        histogram[hits] += 1
        if hits >= 11:
            rich.add(candidate)
    require(histogram == Counter({4: 33850, 5: 92, 11: 5}),
            'fixed-centre histogram regression')
    require(subsets == 35960 and rich == set(coeffs),
            'fixed centre has an additional eleven-hit cubic')
    # Each t-hit cubic is reconstructed exactly choose(t,4) times.
    from math import comb
    require(sum(count * comb(t, 4) for t, count in histogram.items()) == subsets,
            'interpolation multiplicities do not partition the four-sets')
    print('CUBIC FIXED-CENTRE AUDIT p', p, 'four-sets', subsets,
          'exact histogram', dict(sorted(histogram.items())))
    return dict(sorted(histogram.items()))


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--certificate', help='optional exact JSON output, e.g. /tmp/lines32.json')
    parser.add_argument('--audit-cubic-center', action='store_true',
                        help='also exhaust the prior cubic centre at the budget-five prime')
    args = parser.parse_args()
    patterns = [check_pattern(*case) for case in CASES]
    upper_certificates()
    fields = []
    for budget, c, witness in PRIME_DATA:
        p, z = check_prime(budget, c, witness)
        evaluated = [specialize(pattern, p, z) for pattern in patterns]
        # An independent exact coset check; the written theorem covers every coset.
        for pattern in patterns:
            specialize(pattern, p, z, coset=7)
        fields.append({'budget': budget, 'prime': p, 'root': z,
                       'primality_witness': witness, 'evaluations': evaluated})
        print('FIELD budget', budget, 'p', p, 'z', z,
              'first failure', 24 if budget == 4 else 25)
    cubic_audit = None
    if args.audit_cubic_center:
        p, z = check_prime(*PRIME_DATA[1])
        cubic_audit = {'prime': p, 'root': z, 'histogram': audit_cubic_center(p, z)}
    for pattern in patterns:
        print('LOWER', pattern['words'], 'words;', pattern['distinct_products'],
              'products; exact hits', [len(h) for h in pattern['hits']])
        print('BLOCKS', pattern['blocks'])
    if args.certificate:
        with open(args.certificate, 'w', encoding='utf-8') as out:
            json.dump({'patterns': patterns, 'fields': fields, 'cubic_audit': cubic_audit},
                      out, indent=2)
            out.write('\n')
    print('PASS: exact list thresholds 24 at budget 4; 25 at budgets 5, 6, 7.')


if __name__ == '__main__':
    main()
