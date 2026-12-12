#!/usr/bin/env python3
"""Exact separation and arithmetic certificates for mca-derivative-pole.md.

Run with uv run --python 3.12 --with python-flint python <this script>.
The matrix is a proposed basis. Its generation and quality are not trusted.
"""
import json
import subprocess
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat
from probe_mu64_unit_lattice import orthogonal_lengths, require
from probe_mu128_balanced_weight import enclosed_coordinates
from probe_padded_deep_mca import BLS, fit

HERE = Path(__file__).resolve().parent
ODDS = range(1, 128, 2)
WEIGHTS = (64, 32, 20, 13, 8, 6)
M = 2**22


def rational_separation():
    """Independence in Q[z]/(z^128+1)."""
    columns = []
    for a in ODDS:
        coeffs = [0]*128
        for s in range(1, 128):
            e = a*s % 256
            coeffs[e % 128] += 1 if e < 128 else -1
        columns.append(coeffs[1:65])
    require(int(fmpz_mat(columns).det()) % 3 == 2, "odd minor")


def tree_rows():
    """The weighted sum and the 63 weighted differences of subtree sums."""
    rows = {}

    def visit(j, sign, coords):
        rows[j] = [sign*x for x in coords]
        if j % 2 == 0:
            h = (j & -j).bit_length()-1
            for s, child in ((1, j//2), (-1, 128-j//2)):
                v = coords[:]
                v[j//2] = s*WEIGHTS[h-1]
                visit(child, s*sign, v)

    visit(64, 1, [6]+[0]*63)
    require(set(rows) == set(range(1, 128)), "tree coverage")
    require(fmpz_mat([rows[j] for j in ODDS]).det() != 0, "dependent leaves")
    for j in range(2, 128, 2):
        diff = [x-y for x, y in zip(rows[j//2], rows[128-j//2])]
        require(diff == [2*t for t in rows[j]], "duplication")
    return rows


def cube_radius():
    """Maximum squared length on the signed cube by subtree sums."""
    table = {-1: 0, 1: 0}
    for w in WEIGHTS:
        costs = {}
        for u, x in table.items():
            for v, y in table.items():
                for s in (-1, 1):
                    t = u+v+s
                    costs[t] = max(costs.get(t, 0), x+y+w*w*(u-v)**2)
        table = costs
    radius = max(x+36*u*u for u, x in table.items())
    require(radius == 668020, "cube radius")
    return radius


def kernel_basis(rows):
    p = BLS
    z = pow(7, (p-1)//256, p)
    require((p-1) % 2**30 == 0 and pow(z, 128, p) == p-1, "primitive root")

    def cot(j):
        t = pow(z, j, p)
        return (1+t) * pow(1-t, -1, p) % p

    base = fmpz_mat([rows[j] for j in range(1, 65)])
    inv = base.inv()
    images = [cot(i) for i in range(1, 65)]
    require(gcd(images[0], p) == 1, "index p")

    def pairing(matrix):
        coordinates, den = (matrix*inv).numer_denom()
        require(den == 1, "outside row lattice")
        return [sum(int(a)*b for a, b in zip(v, images)) % p for v in coordinates.tolist()]

    require(pairing(fmpz_mat([rows[j] for j in range(1, 128)])) ==
            [cot(j) for j in range(1, 128)], "congruence images")
    basis = fmpz_mat(json.loads((HERE / 'mca_derivative_bls_basis.json').read_text()))
    require(basis.nrows() == basis.ncols() == 64, "basis shape")
    require(pairing(basis) == [0]*64, "outside congruence kernel")
    require(abs(basis.det()) == abs(base.det())*p, "wrong kernel index")
    return basis


def separation(basis, radius):
    gram = basis*basis.transpose()
    mu, lengths = orthogonal_lengths([list(map(int, r)) for r in gram.tolist()])
    with TemporaryDirectory() as folder:
        binary = Path(folder)/'enclosure'
        subprocess.run(['c++', '-O3', '-std=c++17', HERE/'probe_lattice_enclosure.cpp',
                        '-o', binary], check=True)
        points = list(enclosed_coordinates(binary, mu, lengths, radius))
    require(points == [(0,)*64], "nonzero vector in collision ellipsoid")
    print(f"BLS kernel, dimension 64, squared radius {radius}, only the origin")


def next_level(states, h, height=6):
    """Count distinct outputs by their complete set of attainable states."""
    paired = Counter()
    for (left, x), (right, y) in combinations_with_replacement(states.items(), 2):
        common = frozenset((a,t,r+s) for a,t,d,r in left for b,u,e,s in right
                           if (a,t,d) == (b,u,e))
        if common:
            paired[common] += x*y if left == right else 2*x*y
    out = Counter()
    for pairs, x in paired.items():
        for bit in (0, 1):
            item = frozenset((a,t+d,d,r+1+d) for b,t,r in pairs for d in (-1,0,1)
                             if abs(t+d) <= height-h for s in ((-1,1) if d == 0 else (0,))
                             for a in (2*b+bit-1-s,) if a in (0,1))
            if item:
                out[item] += x
    return out


@lru_cache(None)
def add_sizes(x, y):
    """Minkowski sum of sets of sizes represented by bit masks."""
    z = 0
    while x:
        z |= y << ((x & -x).bit_length()-1)
        x &= x-1
    return z


def count_top(states, bit, target=130):
    """Count the root joins, avoiding the full expansion of the top level."""
    possible = ((0, 0), (1, 0)) if bit == 0 else ((0, -1), (0, 1))
    keys = [(a,t,d) for a,t in possible for d in (-1,0,1)]
    reduced = Counter()
    for item, x in states.items():
        sizes = defaultdict(int)
        for a,t,d,r in item:
            sizes[a,t,d] |= 1 << r
        key = tuple(sizes[k] for k in keys)
        if any(key):
            reduced[key] += x

    # The parent deviation is -t. Encode its three possible values
    # in separate blocks of 256 bits. Total size is at most 126.
    final = Counter()
    shifts = [(1-t)*256 + 1-t for a,t in possible]
    for (l,x), (r,y) in combinations_with_replacement(reduced.items(), 2):
        one = add_sizes(l[0],r[0]) | add_sizes(l[1],r[1]) | add_sizes(l[2],r[2])
        two = add_sizes(l[3],r[3]) | add_sizes(l[4],r[4]) | add_sizes(l[5],r[5])
        key = (one << shifts[0]) | (two << shifts[1])
        if key:
            final[key] += x*y if l == r else 2*x*y
    # Index every possible right output by its attainable states.
    buckets = defaultdict(int)
    for i, key in enumerate(final):
        while key:
            j = (key & -key).bit_length()-1
            buckets[j] |= 1 << i
            key &= key-1
    total = 0
    # Precompute the sum of counts for each byte of the hit mask.
    counts = list(final.values())
    subtotals = []
    for start in range(0, len(counts), 8):
        sums = [0]
        for y in counts[start:start+8]:
            sums += [z+y for z in sums]
        subtotals.append(sums)
    for key,x in final.items():
        hits = 0
        while key:
            j = (key & -key).bit_length()-1
            hits |= buckets[(j//256)*256+target-j%256]
            key &= key-1
        total += x*sum(t[b] for t, b in zip(subtotals, hits.to_bytes(len(subtotals), "little")))
    return total


def small_control():
    """Direct enumeration and interpolation at h=32 on a 128-site grid."""
    p, m, k = 65537, 4, 64
    root = pow(3, (p-1)//128, p)
    grid = [pow(root, j, p) for j in range(128)]
    z = pow(root, m, p)
    require(len(set(grid)) == 128 and pow(z, 16, p) == p-1, "control domain")
    # Each block selects 0, 1 or 2 roots from each of two inverse pairs.
    choices = [(0,0,0), (2,0,0)] + [(1,x,y) for x,y in product((-1,1), repeat=2)]
    seen, phases = set(), defaultdict(list)
    for blocks in product(choices, repeat=7):
        if sum(b[0] for b in blocks) != 9:
            continue
        if any(blocks[3][0]+blocks[1 if j in (1,7) else 5][0]+blocks[j-1][0] != 3
               for j in (1,3,5,7)):
            continue
        exps = [-8]
        for j, (c, a, b) in enumerate(blocks, 1):
            if c == 1:
                exps.extend([j*a, (16-j)*b])
            elif c == 2:
                exps.extend([j, -j, 16-j, j-16])
        roots = [pow(z, e, p) for e in exps]
        require(len(set(roots)) == 19, "control mask")
        phase = tuple(prod(y-r for r in roots) % p for y in (0,1,-1))
        phases[phase].append(roots)
        # Evaluate the sum of cotangents directly in the large field.
        z32 = pow(7, (BLS-1)//32, BLS)
        seen.add(sum((1+pow(z32, e, BLS))*pow(1-pow(z32, e, BLS), -1, BLS)
                     for e in exps) % BLS)
    states = Counter({frozenset(((a,0,0,0),)): 1 for a in (0,1)})
    for h in (1,2):
        states = next_level(states, h, 3)
    require(len(seen) == sum(count_top(states, b, 18) for b in (0,1)), "direct image count")
    require(len(phases) <= 64, "control phase count")
    masks = max(phases.values(), key=len)
    require(len(masks) > 1, "empty control")
    fibers = defaultdict(list)
    for x in grid:
        fibers[pow(x, m, p)].append(x)
    padding = fibers[pow(z, 8, p)][:-1]
    scale = {x: prod(x-a for a in padding) % p for x in grid}
    u = {x: scale[x]*prod(y-r for r in masks[0])*pow(y*(y*y-1), -1, p) % p
         for y in fibers if y not in (1,p-1) for x in fibers[y]}
    labels = set()
    for pole in (1, p-1):
        derivatives = {}
        for mask in masks:
            derivative = sum(prod(pole-r for r in mask if r != a) for a in mask)
            derivatives[derivative % p] = mask
        reference = sum(prod(pole-r for r in masks[0] if r != a) for a in masks[0])
        amplitudes = {(reference-d)*pow(2, -1, p) % p: mask for d,mask in derivatives.items()}
        for j in (0,2):
            beta = next(b for b in range(p) if all((c-b) % p not in labels for c in amplitudes))
            for c, mask in amplitudes.items():
                label = (c-beta) % p
                labels.add(label)
                old = padding+[x for y in mask for x in fibers[y]]
                new = fibers[pole][j:j+2]
                points = old[:k]
                values = [u[x] for x in points]
                require(len(old) == 79 and all(fit(points, values, x, p) == u[x]
                                                for x in old[k:]), "old agreements")
                require(all(scale[x] and fit(points, values, x, p) == (beta+label)*scale[x] % p
                            for x in new), "fresh agreements and nonzero direction")
    print(f"Control at h=32, {len(seen)} signatures, {len(labels)} distinct bad labels")


def projected_size():
    states = Counter({frozenset(((a,0,0,0),)): 1 for a in (0,1)})
    for h, expected in enumerate((4, 8, 20, 148, 5544), start=1):
        states = next_level(states, h)
        require(len(states) == expected, "carry recurrence")
    even = count_top(states, 0)
    odd = count_top(states, 1)
    require((even, odd) == (14606394233826227603889584601043888384,
                            1395301585294548106269343086440100424), "signature count")
    size = (2*(even+odd)+511)//512
    print(f"Formal signatures per pole {even+odd}, projected sum in one phase >= {size}")
    return size


def arithmetic(size):
    t = 132*M-1
    require(127*M+M-1 == 2**29-1 and t >= 2**29, "degree or agreement")
    budget = BLS//2**128
    groups = budget//size+1
    extra = M//groups
    require(groups*size > budget and 2*groups*size**2 < BLS, "BLS translations")
    require((groups, extra, 2**30-t-extra) == (2466, 1700, 520091997), "BLS ceiling")
    print(f"BLS budget {budget}, {groups} groups per pole of {extra}, failure at {2**30-t-extra:,}")
    for g, power in ((765, 117), (600, 112)):
        groups = M//g
        loss = size-(2**128-1)//groups
        exceptions = 4*comb(size, 2)//(128*loss)
        require(954**128 < 2**(5*254) and 0 < exceptions < 2**power, "norm estimate")
        require(2*groups*size**2 < 2**254 and groups*(size-loss+1) >= 2**128, "translations")
        print(f"At most {exceptions} exceptional primes for failure at {2**30-t-g:,}")


if __name__ == '__main__':
    small_control()
    rational_separation()
    separation(kernel_basis(tree_rows()), cube_radius())
    arithmetic(projected_size())
