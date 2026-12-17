#!/usr/bin/env python3
"""Exact subspace-arrangement and RS checks for operational-lossless-lift.md.
No dependencies, random samples, floating point, or disabled assertions.
"""

import argparse
from itertools import product
import json


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def add(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def mul(c, a, p):
    return tuple(c * x % p for x in a)


def span(vs, p, d):
    s = {tuple([0] * d)}
    for v in vs:
        s = {add(x, mul(c, v, p), p) for x in s for c in range(p)}
    return frozenset(s)


def subspaces(p, d):
    pts = list(product(range(p), repeat=d))
    known = {span([], p, d)}
    frontier = list(known)
    while frontier:
        s = frontier.pop()
        for v in pts:
            if v not in s:
                t = frozenset(add(x, mul(c, v, p), p) for x in s for c in range(p))
                if t not in known:
                    known.add(t)
                    frontier.append(t)
    return sorted(known, key=lambda s: (len(s), sorted(s)))


def arrangements(p, d):
    pts = list(product(range(p), repeat=d))
    spaces = subspaces(p, d)
    proper = spaces[:-1]
    point_bit = {v: 1 << i for i, v in enumerate(pts)}
    sm = [sum(point_bit[v] for v in k) for k in proper]
    # For a fixed ordered pair each subspace supplies its operational bad scalars.
    pairs = {}
    for a in pts:
        for b in pts:
            masks = []
            for k in proper:
                masks.append(
                    0
                    if a in k and b in k
                    else sum(1 << z for z in range(p) if add(a, mul(z, b, p), p) in k)
                )
            pairs[a, b] = masks
    # All affine subspaces, retaining the linear span to exclude joint supports.
    affines = {}
    for u in spaces:
        for a in pts:
            coset = frozenset(add(a, x, p) for x in u)
            affines[coset] = span(list(u) + [a], p, d)
    am = []
    for a, v in affines.items():
        am.append(
            (
                len(a),
                [0 if v <= k else sum(point_bit[x] for x in a & k) for k in proper],
            )
        )
    families = range(1 << len(proper))
    basis = [tuple(int(i == j) for j in range(d)) for i in range(d)]
    total = strict = 0
    for family in families:
        js = [j for j in range(len(proper)) if family >> j & 1]
        paircap = 0
        for masks in pairs.values():
            zmask = 0
            for j in js:
                zmask |= masks[j]
            paircap = max(paircap, zmask.bit_count())
        covered = 0
        for j in js:
            covered |= sm[j]
        if paircap < p:
            require(
                covered.bit_count() < len(pts),
                f"no clean vector: {p, d, family, paircap}",
            )
            v = (0,) * d
            for b in basis:
                bad = 0
                for j in js:
                    bad |= pairs[v, b][j]
                z = next(i for i in range(p) if not bad >> i & 1)
                v = add(v, mul(z, b, p), p)
            require(not covered & point_bit[v], f"greedy escape: {p, d, family, v}")
            strict += 1
        for size, masks in am:
            bad = 0
            for j in js:
                bad |= masks[j]
            require(
                p * bad.bit_count() <= paircap * size,
                f"affine bound: {p, d, family, paircap, size, bad}",
            )
        total += 1
    return dict(
        p=p,
        dimension=d,
        subspaces=len(spaces),
        families=total,
        strict_families=strict,
        affine_subspaces=len(am),
    )


def pencil_sharpness():
    """RS degree<k on any distinct sites; affine family with an exact joint core."""
    rows = []
    for p, n, k, t, c in [
        (17, 8, 4, 6, 5),
        (17, 8, 4, 6, 6),
        (17, 8, 4, 6, 7),
        (101, 16, 8, 12, 11),
        (257, 16, 8, 12, 12),
    ]:
        require(k <= t <= n < p and c >= k, "invalid sharpness parameters")
        # Core: (u0,u1)=(0,0). Outside: (-z,1), each z distinct.
        u0 = [0] * c + [-z % p for z in range(n - c)]
        u1 = [0] * c + [1] * (n - c)
        bad = []
        for z in range(p):
            s = [x for x in range(n) if (u0[x] + z * u1[x]) % p == 0]
            # k zero sites force any jointly explaining degree<k pair to be zero.
            nonjoint = any(u0[x] != 0 or u1[x] != 0 for x in s)
            if len(s) >= t and nonjoint:
                bad.append(z)
        demand = max(1, t - c)
        require(len(bad) * demand <= n - c, "joint-core bound failed")
        require(len(bad) == n - c, "sharp profile equality failed")
        rows.append(dict(p=p, n=n, k=k, T=t, core=c, bad=len(bad), demand=demand))
    return rows


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    result = {
        "arrangements": [arrangements(2, 3), arrangements(3, 2)],
        "joint_core_sharpness": pencil_sharpness(),
    }
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
