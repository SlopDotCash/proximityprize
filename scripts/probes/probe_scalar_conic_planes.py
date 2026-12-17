#!/usr/bin/env python3
"""Exact census of every two-dimensional one-active-tag syndrome plane.

Prime fields only. The other active-tag cases are separate.
Each plane has unique basis (1,P),(0,Q): Q has first nonzero coordinate 1,
and P has zero in that coordinate. All active blocks, including infinity,
are enumerated. No translation symmetry is assumed at the infinity block.
A second incidence algorithm checks every seed with --point-control.
"""

from itertools import product
from math import isqrt
import argparse
import json


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def add(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def sub(a, b, p):
    return tuple((x - y) % p for x, y in zip(a, b))


def scale(t, a, p):
    return tuple(t * x % p for x in a)


def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p


def cross(a, b, p):
    return (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )


def vertices(i, p):
    if i == p:
        return ((0, 0, 0), (0, 1, 0), (0, 2, 2))
    return (
        (0, 0, 0),
        (1, (2 * i + 1) % p, i * (i + 1) % p),
        (2, (4 * i + 4) % p, 2 * i * (i + 2) % p),
    )


def normal(i, p):
    return (1, 0, 0) if i == p else (i * i % p, -i % p, 1)


def projective_vectors(p):
    yield from ((0, (1, a, b)) for a, b in product(range(p), repeat=2))
    yield from ((1, (0, 1, a)) for a in range(p))
    yield 2, (0, 0, 1)


def line_data(i, p):
    vs = vertices(i, p)
    edges = [
        (v[0], sub(v[1], v[0], p))
        for v in ((vs[0], vs[1]), (vs[0], vs[2]), (vs[1], vs[2]))
    ]
    lines = list(edges)
    for j in range(p + 1):
        if j == i:
            continue
        ws = vertices(j, p)
        directions = (sub(ws[1], ws[0], p), sub(ws[2], ws[0], p), sub(ws[2], ws[1], p))
        lines.extend((v, d) for v in vs for d in directions)
    # Duplicate affine lines are harmless. Keeping labels makes the coverage explicit.
    return lines


def direct_mask(P, Q, i, p, lines):
    out = 0
    w = normal(i, p)
    wp, wq = dot(w, P, p), dot(w, Q, p)
    for s in range(p):
        z = add(P, scale(s, Q, p), p)
        good = dot(w, z, p) == 0 and (wp != 0 or wq != 0)
        for vertex, d in lines:
            if cross(Q, d, p) == (0, 0, 0):
                continue  # Either empty intersection or the entire plane is joint.
            if cross(sub(z, vertex, p), d, p) == (0, 0, 0):
                good = True
                break
        if good:
            out |= 1 << s
    if any(dot(normal(j, p), Q, p) == 0 and (j != i or wp != 0) for j in range(p + 1)):
        out |= 1 << p
    return out


def point_cover(lines, p):
    """Independent control: explicitly expand every affine support line."""
    directions = {Q: n for n, (_, Q) in enumerate(projective_vectors(p))}
    table = [0] * (p**3)
    for v, d in lines:
        pivot = next(k for k in range(3) if d[k] != 0)
        normalized = scale(pow(d[pivot], -1, p), d, p)
        bit = 1 << directions[normalized]
        for t in range(p):
            z = add(v, scale(t, d, p), p)
            table[(z[0] * p + z[1]) * p + z[2]] |= bit
    return table, directions


def point_mask(P, Q, i, p, table, direction_index):
    """Check each seed by explicit point incidence and nonjoint directions."""
    out = 0
    excluded = ~(1 << direction_index[Q])
    w = normal(i, p)
    wq = dot(w, Q, p)
    x, y, z = P
    qx, qy, qz = Q
    for s in range(p):
        if (table[(x * p + y) * p + z] & excluded) or (
            wq and (w[0] * x + w[1] * y + w[2] * z) % p == 0
        ):
            out |= 1 << s
        x, y, z = (x + qx) % p, (y + qy) % p, (z + qz) % p
    if any(
        dot(normal(j, p), Q, p) == 0 and (j != i or dot(w, P, p) != 0)
        for j in range(p + 1)
    ):
        out |= 1 << p
    return out


def census(p, direct=False, point_control=False):
    require(
        p >= 5 and all(p % d for d in range(2, isqrt(p) + 1)),
        f"not a supported prime: {p}",
    )
    inv = [0] + [pow(a, -1, p) for a in range(1, p)]
    total = 0
    max_bad = -1
    witness = None
    per_block = []
    hist = [0] * (p + 2)
    for i in range(p + 1):
        lines = line_data(i, p)
        w = normal(i, p)
        if point_control:
            cover, direction_index = point_cover(lines, p)
        block_max = 0
        for pivot, Q in projective_vectors(p):
            free = [j for j in range(3) if j != pivot]
            P_values = []
            for a, b in product(range(p), repeat=2):
                P = [0, 0, 0]
                P[free[0]], P[free[1]] = a, b
                P_values.append(tuple(P))
            masks = [0] * (p * p)
            wq = dot(w, Q, p)
            other_factor = any(
                j != i and dot(normal(j, p), Q, p) == 0 for j in range(p + 1)
            )
            for n, P in enumerate(P_values):
                wp = dot(w, P, p)
                if wq:
                    masks[n] |= 1 << (-wp * inv[wq] % p)
                if other_factor or (wq == 0 and wp != 0):
                    masks[n] |= 1 << p
            for vertex, d in lines:
                N = cross(Q, d, p)
                if N == (0, 0, 0):
                    continue
                A, B = N[free[0]], N[free[1]]
                C = dot(N, vertex, p)
                require(A != 0 or B != 0, "invalid quotient-plane line")
                r, t = next(
                    (r, t)
                    for r in range(3)
                    for t in range(r + 1, 3)
                    if (Q[r] * d[t] - Q[t] * d[r]) % p != 0
                )
                den_inv = inv[(Q[r] * d[t] - Q[t] * d[r]) % p]
                if B:
                    points = ((a, (C - A * a) * inv[B] % p) for a in range(p))
                else:
                    points = (((C * inv[A]) % p, b) for b in range(p))
                for a, b in points:
                    n = a * p + b
                    P = P_values[n]
                    s = (
                        ((vertex[r] - P[r]) * d[t] - (vertex[t] - P[t]) * d[r])
                        * den_inv
                        % p
                    )
                    masks[n] |= 1 << s
            for n, mask in enumerate(masks):
                if direct:
                    require(
                        mask == direct_mask(P_values[n], Q, i, p, lines),
                        f"direct mismatch p={p}, i={i}, P={P_values[n]}, Q={Q}",
                    )
                if point_control:
                    require(
                        mask
                        == point_mask(P_values[n], Q, i, p, cover, direction_index),
                        f"point-incidence mismatch p={p}, i={i}, P={P_values[n]}, Q={Q}",
                    )
                count = mask.bit_count()
                hist[count] += 1
                total += 1
                block_max = max(block_max, count)
                if count > max_bad:
                    max_bad = count
                    witness = {
                        "active_block": i,
                        "P": P_values[n],
                        "Q": Q,
                        "bad_seeds": [s for s in range(p + 1) if mask >> s & 1],
                    }
        per_block.append(block_max)
    expected = (p + 1) * p * p * (p * p + p + 1)
    require(total == expected, "plane enumeration count mismatch")
    require(sum(hist) == total, "histogram count mismatch")
    require(max_bad <= 23, "contradicts uniform one-tag theorem")
    expected_max = {5: 6, 7: 8, 11: 12, 13: 14, 17: 18, 19: 18}
    if p in expected_max:
        require(
            max_bad == expected_max[p], "one-tag maximum differs from recorded result"
        )
    return {
        "p": p,
        "planes": total,
        "max_one_tag_bad": max_bad,
        "per_block_max": per_block,
        "histogram": hist,
        "witness": witness,
        "direct_control": direct,
        "point_control": point_control,
        "scope": "one-active-tag, rank-two syndromes only",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--primes", nargs="+", type=int, default=[5, 7, 11, 13, 17, 19])
    parser.add_argument("--direct-five", action="store_true")
    parser.add_argument(
        "--point-control",
        action="store_true",
        help="independent explicit affine-point incidence check of every plane and seed",
    )
    args = parser.parse_args()
    if args.direct_five and 5 not in args.primes:
        parser.error("--direct-five requires including 5 in --primes")
    if len(set(args.primes)) != len(args.primes):
        parser.error("expected distinct primes")
    for p in args.primes:
        print(
            json.dumps(
                census(p, args.direct_five and p == 5, args.point_control),
                sort_keys=True,
            ),
            flush=True,
        )


if __name__ == "__main__":
    main()
