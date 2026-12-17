#!/usr/bin/env python3
"""Uniform two-pole bound in mca-all-pencils.md.

Run with uv run --python 3.12 --with python-flint python <this script>.
The input lattice estimates are verified separately by probe_mca_moving_poles.py.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

from flint import fmpz_poly
from probe_mca_fiber_values import M, P
from probe_mu64_unit_lattice import require

BALANCED = (1, 4, 1)
OMIT = (1, 2, 0)
COST = {-1: 2, 0: 0, 1: 1}
CAP = 4


def initial(weights):
    """Track path shifts from -6 through 6, including an impossible profile."""
    out = {}
    for v in range(-8, 9):
        profile = tuple(COST.get(v+t, CAP) for t in range(-6, 7))
        out[profile] = [fmpz_poly([0]*(1+d)+[weights[1+d]]) if abs(d) <= 1 else fmpz_poly()
                        for d in range(v-6, v+7)]
    return out


def layer(h, left, marked=None, weights=BALANCED):
    """Store exponents shifted by the number of nodes to avoid Laurent powers."""
    out = {}
    pairs = (product(left.items(), marked.items()) if marked is not None else
             combinations_with_replacement(left.items(), 2))
    radius = 7-h
    for (u, a), (v, b) in pairs:
        profile = tuple(min(CAP, 2+u[i+1]+v[i+1], u[i]+v[i], 1+u[i-1]+v[i-1])
                        for i in range(1, 2*radius+2))
        if profile not in out:
            out[profile] = [[] for _ in profile]
        rows = out[profile]
        q = [x*y for x, y in zip(a, b)]
        for i, base in enumerate(rows, 1):
            value = (weights[0]*q[i+1] + weights[1]*q[i].left_shift(1)
                     + weights[2]*q[i-1].left_shift(2))
            if not value:
                continue
            coeffs = value.coeffs()
            base.extend(coeffs[len(base):])
            for j, c in enumerate(coeffs):
                if c > base[j]:
                    base[j] = c
    return {k: list(map(fmpz_poly, rows)) for k, rows in out.items()}


def unbalanced(profiles, a, b, mark, keep):
    """Shift the balanced envelope by the local coefficientwise majorants.

    a counts unit imbalances. b counts doubles. mark is -1 at the central
    inverse pair, 0, 1 or 2 at a block of that imbalance magnitude.
    All shifts in the implementation are doubled.
    """
    if mark == 1 and not a or mark == 2 and not b:
        return Fraction(0)
    n = a-int(mark == 1)
    fac = Fraction(2, 5)**n / 4**b
    direction = 1 if keep else -1
    special = [(0, Fraction(1))]
    if mark == 0:
        special = [(0, Fraction(7, 15)), (2*direction, Fraction(2, 15))]
    if mark == 1:
        special = [(direction, Fraction(7, 15)), (-direction, Fraction(2, 15))]
    bound = Fraction(0)
    for extra, coeff in special:
        for flip in range(n+1):
            shift = 2*flip - n + extra
            if a % 2 == 0:
                j = (4-shift)//2
                u = max(int(rows[1][63+j]) for rows in profiles.values())
                u *= 1 if mark == -1 else 2
            elif mark == -1:
                j = (5-2*int(keep)-shift)//2
                u = max(int(rows[1][63+j]) for rows in profiles.values())
            else:
                j = (3-shift)//2
                u = max(int(rows[0][63+j]+rows[2][64+j]) for rows in profiles.values())
            bound += fac * coeff * comb(n, flip) * u
    return bound


def envelopes():
    layers = [None, initial(BALANCED)]
    for h in range(2, 7):
        layers.append(layer(h, layers[-1]))
    require(list(map(len, layers[1:])) == [16, 37, 71, 55, 39, 23], "profile count")
    base = layers[6]
    upper = max(int(rows[1][65]) for key, rows in base.items() if key[1])
    for mark in range(1, 7):
        table = (initial(OMIT) if mark == 1 else layer(mark, layers[mark-1], weights=OMIT))
        for h in range(mark+1, 7):
            table = layer(h, layers[h-1], table)
        upper = max(upper, 2*max(int(rows[1][65]) for key, rows in table.items() if key[1]))
    print("Nonzero path with one omission", upper, flush=True)
    other = max(unbalanced(base, a, b, mark, False)
                for a, b, mark in product(range(7), range(2), range(-1, 3)) if a or b)
    mandatory = max(unbalanced(base, a, b, mark, True)
                    for a, b, mark in product(range(7), range(2), range(-1, 3)))
    print("Imbalanced omission", int(other), "mandatory", int(mandatory), flush=True)
    return max(upper, other), mandatory


def merge(h, left, right, mark):
    """Group orientations by their attainable (path sum, block sum) pairs."""
    result = defaultdict(int)
    for (l, a), (r, b) in product(left.items(), right.items()):
        common = {(t, u+v) for t, u in l for s, v in r if t == s}
        for shifts, weight in (((0,), 2 if mark else 4), ((-1,) if mark else (-1, 1), 1)):
            key = frozenset((t+j, u+j) for t, u in common for j in shifts
                            if abs(t+j) <= 6-h)
            if key:
                result[key] += weight*a*b
    return result


def top_counts(left, right):
    """At the top only three possible child sums need to be tested."""
    def bits(table, reflect):
        for state, count in table.items():
            masks = [0, 0, 0]
            for t, u in state:
                v = 2+t-u if reflect else u
                masks[t] |= 1 << (v+40)
            yield masks, count

    total = 0
    for (l, a), (r, b) in product(bits(left, False), bits(right, True)):
        choices = (4 if l[0] & r[0] else 0) + int(bool((l[-1] & r[-1]) | (l[1] & r[1])))
        total += choices*a*b
    return 2*total


def orientations():
    ordinary = [{frozenset({(0, 0)}): 1}]
    for h in range(1, 6):
        ordinary.append(merge(h, ordinary[-1], ordinary[-1], False))
    totals = []
    for mark in range(1, 6):
        table = merge(mark, ordinary[mark-1], ordinary[mark-1], True)
        for h in range(mark+1, 6):
            table = merge(h, ordinary[h-1], table, False)
        totals.append(top_counts(ordinary[5], table))
    print("Zero path, marked heights 1 through 5", totals, flush=True)
    return max(totals)


def rotated_punctures():
    """Run the last-site subset-product check in each required indexing."""
    for power in (32, 64):
        for unit in range(1, 256//power, 2):
            z = pow(7, unit*((P-1)//256), P)
            rho = pow(z, power, P)
            values = {1}
            for j in range(1, 32, 2):
                ratio = (rho-pow(z, -j, P))*pow(rho-pow(z, j, P), -1, P) % P
                values |= {x*ratio % P for x in values}
            require(len(values) == 2**16, "rotated puncture")


def arithmetic():
    omit, keep = envelopes()
    omit = max(orientations(), omit)
    require(omit <= 222*10**35 and keep <= 348*10**35, "occupancy bound")
    c = 106673471897867527514560635575389998208
    require(8*c*c < (209*10**35)**2 * 2**8, "seven unit imbalances")
    rotated_punctures()
    # A height-two subtree has at most three completions for a given
    # common shift, and at most one shift with all three completions.
    # Hence a height-three subtree has at most 3^2 + 2*2^2 completions.
    patterns = 2 * 3**7 * (3**2 + 2*2**2)**8
    tail = (8*c+2**24-1)//2**24
    error = 2**64 * patterns + tail
    regular_cap = (222*10**35+511)//512 + error
    mandatory_cap = (348*10**35+511)//512 + error
    paths = 2155615762788610795634894015020657
    g = 2452
    require((2*M+1)*2**85 < regular_cap < mandatory_cap and
            2*paths < mandatory_cap, "active and inactive capacities")
    require(2*g*(regular_cap+256*mandatory_cap) <= M*regular_cap, "large groups")
    two_poles = 2*M*regular_cap//g
    canceled = (M//g)*mandatory_cap
    bound = 1 + M*M + max(two_poles, canceled, 2*M+1)
    print("Per pole", regular_cap, mandatory_cap)
    print("Two poles", two_poles, "canceled", canceled)
    print("Bound", bound, "budget", P//2**128)
    require(bound < P//2**128, "safety")


if __name__ == "__main__":
    arithmetic()
