#!/usr/bin/env python3
"""Lane 19 audit: independent exact recount of M_8 for the 29-label pair.

Claim audited (commit cb7a8642dd, sixteen-cubic-double-extra.md): on mu_16,
k = 4, a received pair built from three cubic heads, with the hole at site 0
chosen to complete two further seven-hit decoders, has at least 29 finite
MCA-bad scalars at eight errors outside the note's exceptional characteristics
{3, 7, 17, 31, 47, 79, 113}, for a suitable primitive sixteenth root (the
note's verifier selects the root; the domain as a set does not depend on it).

No code is shared with the audited probe.  The pair is rebuilt from the
formulas of the note over F_p; the two outside decoders are found by solving
the syndrome equations on their supports; the hole value is the solution of
the two resulting linear equations; then the COMPLETE bad set of the literal
definition is enumerated over all site sets of size >= 8 (function bad_set of
s16_l19_sixteen_triangle_m8.py).

Usage: python3 s16_l19_sixteen_double_extra_m8.py [p ...]
"""
import random
import sys
from s16_l19_sixteen_triangle_m8 import N, bad_set, is_prime

ASSIGN = [None, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0]
OUTSIDE = [(2, 3, 11, 12, 13, 14, 15), (5, 6, 9, 10, 11, 12, 13)]
NOTE_BAD = {3, 7, 17, 31, 47, 79, 113}


def roots16(p):
    seen = []
    for g in range(2, p):
        z = pow(g, (p - 1) // 16, p)
        if pow(z, 8, p) == p - 1 and z not in seen:
            seen.append(z)
        if len(seen) == 8:
            break
    return seen


def lagrange(p, xs, nodes, vals, x):
    total = 0
    for a in nodes:
        w = 1
        for b in nodes:
            if b != a:
                w = w * (x - xs[b]) % p * pow(xs[a] - xs[b], -1, p) % p
        total = (total + w * vals[a]) % p
    return total


def build(p, z):
    xs = [pow(z, j, p) for j in range(N)]

    def A(x):
        return (x - xs[7]) * (x - xs[1]) % p

    def B(x):
        return (x - xs[15]) * (x - xs[6]) % p

    c, d = xs[2], xs[9]
    Dc = (c - d) * A(c) * A(d) % p
    s = B(c) * A(d) % p
    t = B(d) * A(c) % p

    def head(i, x):
        if i == 0:
            return (0, 0)
        if i == 1:
            n0 = (s * (x - d) - t * (x - c)) % p
            n1 = (c * s * (x - d) - d * t * (x - c)) % p
            return (A(x) * n0 % p, A(x) * n1 % p)
        return (Dc * B(x) % p, Dc * x * B(x) % p)

    u, v = [0] * N, [0] * N
    for j, h in enumerate(ASSIGN):
        if h is not None:
            u[j], v[j] = head(h, xs[j])
    # outside decoders: direction (al, be) with al*u + be*v cubic on the support
    rows = []
    for S in OUTSIDE:
        base, rest = S[:4], S[4:]
        su = [(u[j] - lagrange(p, xs, base, u, xs[j])) % p for j in rest]
        sv = [(v[j] - lagrange(p, xs, base, v, xs[j])) % p for j in rest]
        if not any(su) and not any(sv):
            return None
        i = next(i for i in range(3) if su[i] or sv[i])
        al, be = sv[i], (-su[i]) % p
        if any((al * a + be * b) % p for a, b in zip(su, sv)):
            return None                       # no seven-hit decoder on S
        w = {a: (al * u[a] + be * v[a]) % p for a in base}
        rows.append((al, be, lagrange(p, xs, base, w, xs[0])))
    (a1, b1, f1), (a2, b2, f2) = rows
    det = (a1 * b2 - a2 * b1) % p
    if det == 0:
        return None
    inv = pow(det, -1, p)
    u[0] = (f1 * b2 - f2 * b1) * inv % p
    v[0] = (a1 * f2 - a2 * f1) * inv % p
    return xs, u, v


def run(p, seed=19):
    """Per primitive root: exact size of the bad set (None if no certificate).

    The bad set is counted on the affine line u + gamma v, so a change of basis
    can send one projective label to infinity.  Three independent random changes
    are scored and the largest count kept.
    """
    rng = random.Random(seed)
    counts = []
    for z in roots16(p):
        made = build(p, z)
        if made is None:
            counts.append(None)
            continue
        xs, u, v = made
        best = 0
        for _ in range(3):
            while True:
                a, b, c, d = (rng.randrange(p) for _ in range(4))
                if (a * d - b * c) % p:
                    break
            uu = [(a * x + b * y) % p for x, y in zip(u, v)]
            vv = [(c * x + d * y) % p for x, y in zip(u, v)]
            best = max(best, len(bad_set(p, xs, uu, vv)))
        counts.append(best)
    return counts


if __name__ == "__main__":
    primes = [int(a) for a in sys.argv[1:]]
    if not primes:
        primes = [q for q in range(17, 1300) if q % 16 == 1 and is_prime(q)] + [65537, 786433]
    for p in primes:
        counts = run(p)
        flag = "listed-exceptional" if p in NOTE_BAD else "generic"
        good = sum(1 for c in counts if c is not None and c >= 29)
        top = max(c for c in counts if c is not None)
        verdict = "ok" if good or flag != "generic" else "NO-ROOT-REACHES-29"
        print(f"p={p} sizes per primitive root={counts} roots reaching 29: {good}/8 "
              f"max={top} {flag} {verdict}", flush=True)
