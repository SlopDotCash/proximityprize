#!/usr/bin/env python3
"""Five cubics on mu_32: exact upper census and integral 11-hit certificate.

Standard library only; no floating point, solver, external tables or imports.
See docs/research/proximity-gap/pp26-small.md for completeness and transfer.
The default census uses affine exponent orbits, valid AFTER lifting to Q(zeta).
--rotation-only instead exhausts the actual reference field without Galois use.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt
import json

N = 32
SUPPORTS = tuple(combinations(range(N), 3))
MASKS = tuple(sum(1 << j for j in s) for s in SUPPORTS)
SPONSOR_PRIME = (2**65 + 94) * 2**65 + 1
SPONSOR_ROOT = 514396923735585674686581568049091160487
LOWER_ROOTS = ((0, 1, 16), (3, 17, 31), (4, 17, 20), (12, 17, 28))
LOWER_ANCHORS = (9, 7, 15)
# A support certificate for the received word: choose this common value at j.
LOWER_BLOCKS = (
    (0, 1), (0, 1), (4,), (0, 2), (0, 3), (2, 3), (4,), (1, 3),
    (4,), (1, 2, 3), (4,), (3,), (0, 4), (3,), (3,), (1, 3, 4),
    (0, 1), (0, 2, 3, 4), (3,), (2,), (0, 3), (2, 4), (2,), (1, 4),
    (2,), (1, 2, 4), (1,), (1,), (0, 4), (1, 2), (0,), (0, 2),
)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_by_trial(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def root32(p):
    require((p - 1) % 32 == 0, "field has no prescribed subgroup")
    for a in range(2, p):
        z = pow(a, (p - 1) // 32, p)
        if pow(z, 16, p) == p - 1:
            return z
    raise ArithmeticError("no primitive root found")


def polynomial(s, sites, p):
    c = [1]
    for j in s:
        d = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            d[i] = (d[i] - sites[j] * a) % p
            d[i + 1] = (d[i + 1] + a) % p
        c = d
    return tuple(c)


def evaluate(c, x, p):
    v = 0
    for a in reversed(c):
        v = (v * x + a) % p
    return v


def canonical(s, rotation_only=False):
    multipliers = (1,) if rotation_only else range(1, 32, 2)
    return min(tuple(sorted((a * (j - b)) % 32 for j in s))
               for a in multipliers for b in s)


def maximum_marks(rows):
    return sum(max(Counter(column).values()) for column in zip(*rows))


def coincidences(a, b):
    return sum(x == y for x, y in zip(a, b))


def census(p, rotation_only=False, certificate=None):
    require(prime_by_trial(p), "reference modulus is not prime")
    z = root32(p)
    sites = tuple(pow(z, j, p) for j in range(32))
    require(len(set(sites)) == 32, "noninjective evaluation grid")
    polys = tuple(polynomial(s, sites, p) for s in SUPPORTS)
    poly_index = {c: i for i, c in enumerate(polys)}
    require(len(poly_index) == 4960, "vanishers are not distinct")
    values = tuple(tuple(evaluate(c, x, p) for x in sites) for c in polys)
    inverses = tuple(tuple(pow(v, -1, p) if v else 0 for v in vs)
                     for vs in values)
    reps = [i for i, s in enumerate(SUPPORTS) if s == canonical(s, rotation_only)]
    require(len(reps) == (155 if rotation_only else 18), "orbit regression")
    stats = Counter(representatives=len(reps))
    near_records = []
    manifest = []
    peak = 0

    @lru_cache(None)
    def neighbors(i):
        """ALL c*F_j such that F_i-c*F_j has three distinct grid roots.

        Equal root sets are intentionally omitted: with the zero word they
        already spend three units of the available two-unit penalty.
        """
        out = []
        for j in range(4960):
            shared = (MASKS[i] & MASKS[j]).bit_count()
            if shared == 3:
                continue
            counts = Counter(values[i][h] * inverses[j][h] % p
                             for h in range(32) if values[i][h] and values[j][h])
            for c, count in counts.items():
                if count + shared != 3:
                    continue
                # Independent coefficient check: the difference must itself
                # be a nonzero scalar multiple of one of the monic vanishers.
                difference = tuple((a - c * b) % p for a, b in zip(polys[i], polys[j]))
                require(difference[3] != 0, "three roots but degree below three")
                inv = pow(difference[3], -1, p)
                monic = tuple(a * inv % p for a in difference)
                require(monic in poly_index, "neighbor failed coefficient test")
                out.append((j, c))
        return tuple(sorted(out))

    def scaled(node):
        j, c = node
        return tuple(c * v % p for v in values[j])

    zero = (0,) * 32
    for a in reps:
        before = stats.copy()
        local_peak = 0
        for b, cb in neighbors(a):
            if MASKS[a] & MASKS[b]:
                continue
            va, vb = values[a], scaled((b, cb))
            pool = set(neighbors(a)) | {(d, cd * cb % p) for d, cd in neighbors(b)}
            pool.discard((a, 1))
            pool.discard((b, cb))
            good = []
            for node in sorted(pool):
                vc = scaled(node)
                r1, r2 = coincidences(va, vc), coincidences(vb, vc)
                deficiency = 6 - r1 - r2
                if deficiency > 2:
                    continue
                # The six pairs of 0,A,B,C supply 12+r1+r2 roots.
                penalty = 32 + 12 + r1 + r2 - maximum_marks((zero, va, vb, vc))
                require(penalty >= 0, "negative partition penalty")
                if deficiency + penalty <= 2:
                    good.append((node, vc, deficiency))
            stats['triangles'] += 1
            stats['retained_nodes'] += len(good)
            for (cn, vc, dc), (dn, vd, dd) in combinations(good, 2):
                if cn[0] == dn[0]:
                    continue  # three common roots with zero; penalty >= 3
                if dc + dd + 3 - coincidences(vc, vd) > 2:
                    continue
                stats['near_cliques'] += 1
                score = maximum_marks((zero, va, vb, vc, vd))
                peak = max(peak, score)
                local_peak = max(local_peak, score)
                record = [SUPPORTS[a], [SUPPORTS[b], cb],
                          [SUPPORTS[cn[0]], cn[1]], [SUPPORTS[dn[0]], dn[1]], score]
                near_records.append(record)
                require(score < 60, f"five-word obstruction survived: {record}")
        manifest.append([SUPPORTS[a], stats['triangles'] - before['triangles'],
                         stats['retained_nodes'] - before['retained_nodes'],
                         stats['near_cliques'] - before['near_cliques'], local_peak])
    payload = {'prime': p, 'root': z, 'rotation_only': rotation_only,
               'stats': dict(stats), 'peak': peak, 'manifest': manifest,
               'near_cliques': near_records}
    encoded = json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()
    if certificate:
        with open(certificate, 'w', encoding='utf-8') as out:
            json.dump(payload, out, indent=2)
            out.write('\n')
    if p == 65537 and not rotation_only:
        require(dict(stats) == {'representatives': 18, 'triangles': 78,
                               'retained_nodes': 277, 'near_cliques': 194},
                'census count regression')
        require(peak == 55, 'census peak regression')
    print('CENSUS', p, dict(stats), 'restricted peak', peak,
          'sha256', sha256(encoded).hexdigest(), flush=True)
    return payload


# Exact arithmetic in Z[z]/(z^16+1); separate from modular census arithmetic.
ZERO = (0,) * 16
ONE = (1,) + (0,) * 15


def root(j):
    j %= 32
    return tuple((1 if j < 16 else -1) if k == j % 16 else 0 for k in range(16))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def multiply(a, b):
    out = [0] * 16
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % 16] += x * y * (1 if i + j < 16 else -1)
    return tuple(out)


def vanisher(s, j):
    v = ONE
    for k in s:
        v = multiply(v, subtract(root(j), root(k)))
    return v


def product(elements):
    out = ONE
    for a in elements:
        out = multiply(out, a)
    return out


def witness():
    a, *others = LOWER_ROOTS
    denominators = [vanisher(s, t) for s, t in zip(others, LOWER_ANCHORS)]
    scales = [product(denominators)]
    for i, t in enumerate(LOWER_ANCHORS):
        scales.append(product([vanisher(a, t)] +
                              [v for j, v in enumerate(denominators) if j != i]))
    rows = [(ZERO,) * 32] + [tuple(multiply(c, vanisher(s, j)) for j in range(32))
                            for s, c in zip(LOWER_ROOTS, scales)]
    counts = Counter()
    for j, block in enumerate(LOWER_BLOCKS):
        require(all(rows[h][j] == rows[block[0]][j] for h in block),
                f'integral support failure at {j}')
        counts.update(block)
    require(counts == Counter({h: 11 for h in range(5)}), 'unbalanced lower supports')
    require(len(set(LOWER_ROOTS)) == 4, 'root sets fail to distinguish words')
    for s, t in zip(others, LOWER_ANCHORS):
        require(t not in s and t not in a, 'zero scale or denominator')
    require(multiply(root(16), root(16)) == ONE, 'cyclotomic arithmetic regression')
    # Independently specialize the divided formulas to the actual sponsor field.
    p, z = SPONSOR_PRIME, SPONSOR_ROOT
    sites = [pow(z, j, p) for j in range(32)]
    f = [tuple(evaluate(polynomial(s, sites, p), x, p) for x in sites)
         for s in LOWER_ROOTS]
    cs = [1] + [f[0][t] * pow(f[i + 1][t], -1, p) % p
                for i, t in enumerate(LOWER_ANCHORS)]
    finite_rows = [(0,) * 32] + [tuple(c * x % p for x in row) for c, row in zip(cs, f)]
    center = [finite_rows[block[0]][j] for j, block in enumerate(LOWER_BLOCKS)]
    hits = [[j for j in range(32) if row[j] == center[j]] for row in finite_rows]
    require([len(s) for s in hits] == [11] * 5, 'specialized hit count regression')
    print('WITNESS integral identities and sponsor-field exact supports:', hits)


def prime_certificate():
    p = SPONSOR_PRIME
    factor = 3 * 2**65
    require((p - 1) % factor == 0 and factor**2 > p, 'Pocklington factor size')
    require(pow(5, p - 1, p) == 1, 'Pocklington power')
    for q in (2, 3):
        require(gcd(pow(5, (p - 1) // q, p) - 1, p) == 1, 'Pocklington gcd')
    require(pow(SPONSOR_ROOT, 16, p) == p - 1, 'sponsor root order')
    require(pow(SPONSOR_ROOT, 32, p) == 1, 'sponsor root power')
    require(p // 2**128 == 4 and 2**104 < p < 2**256, 'sponsor range')
    print('PRIME', p, 'Pocklington witness 5; budget 4; primitive root', SPONSOR_ROOT)


def partition_regressions():
    """Check the local charge and its monotonicity on every labelled partition."""
    def partitions(prefix=()):
        if len(prefix) == 5:
            yield prefix
            return
        for a in range(max(prefix, default=-1) + 2):
            yield from partitions(prefix + (a,))
    count = 0
    for part in partitions():
        old = 0
        for length in range(1, 6):
            sizes = Counter(part[:length]).values()
            charge = sum(s * (s - 1) // 2 for s in sizes) - max(sizes) + 1
            require(charge >= old, 'partition charge is not monotone')
            old = charge
        count += 1
    require(count == 52, 'partition enumeration regression')
    # At most two lost roots in K5 always admit the claimed choice of anchors.
    edges = tuple(combinations(range(5), 2))
    patterns = [()] + [(e,) for e in edges] + list(combinations(edges, 2))
    for missing in patterns:
        incident = {v: sum(v in e for e in missing) for v in range(5)}
        universal = [v for v in range(5) if incident[v] == 0]
        require(universal, 'missing universal head')
        for zero in universal:
            remaining = [v for v in range(5) if v != zero]
            candidates = [v for v in remaining if incident[v] == 0]
            if candidates:
                continue
            require(len(missing) == 2 and len(set(sum(missing, ()))) == 4,
                    'nonmatching exceptional graph')
            for a, b in combinations(remaining, 2):
                if (a, b) in missing:
                    continue
                require(all(tuple(sorted((a, c))) not in missing or
                            tuple(sorted((b, c))) not in missing
                            for c in remaining if c not in (a, b)),
                        'full-neighbor cover failed')
    print('REGRESSIONS 52 partitions and 56 missing-edge graphs passed')



def transfer_regressions():
    """Expand every allowed tree formula; check the exact real-norm budget."""
    checked = 0
    largest = 0
    for attach_c in ('A', 'B'):
        for attach_d in ('A', 'B'):
            scalars = {'A': ([], []), 'B': ([('A', 's')], [('B', 's')])}
            for head, anchor, at in (('C', attach_c, 't'), ('D', attach_d, 'u')):
                num, den = scalars[anchor]
                scalars[head] = (num + [(anchor, at)], den + [(head, at)])
            for h, k in combinations('ABCD', 2):
                hn, hd = scalars[h]
                kn, kd = scalars[k]
                left = Counter(hn + [(h, 'x')] + kd)
                right = Counter(kn + [(k, 'x')] + hd)
                common = left & right
                left -= common
                right -= common
                lf, rf = list(left.elements()), list(right.elements())
                require(len(lf) == len(rf) <= 4, 'comparison exceeds four cubic factors')
                require(Counter(a for a, _ in lf) == Counter(a for a, _ in rf),
                        'unbalanced support phase under conjugation')
                require(Counter(x for _, x in lf) == Counter(x for _, x in rf),
                        'unbalanced evaluation phase under conjugation')
                largest = max(largest, len(lf))
                checked += 1
    require(checked == 24 and largest == 4, 'transfer formula regression')
    require(16 * (3 * largest + 1) == 208 and 2 * 104 == 208,
            'norm exponent regression')
    print('TRANSFER 24 tree comparisons; at most 12 chord factors per side; norm <= 2^208')


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--prime', type=int, default=65537)
    parser.add_argument('--rotation-only', action='store_true')
    parser.add_argument('--certificate', help='optional JSON transcript path, e.g. /tmp/pp26.json')
    parser.add_argument('--witness-only', action='store_true')
    args = parser.parse_args()
    prime_certificate()
    witness()
    partition_regressions()
    transfer_regressions()
    if not args.witness_only:
        census(args.prime, args.rotation_only, args.certificate)
    print('PASS: see the note for the written completeness and characteristic-transfer proof.')


if __name__ == '__main__':
    main()
