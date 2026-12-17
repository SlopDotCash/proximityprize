#!/usr/bin/env python3
"""Exact checks for the one-fold tower step: conjugate collinearity and fold-profile blindness.

Notation: n = 2h, base domain mu_h, cover domain mu_n, cover code RS[mu_n, 2*kappa].  An even
line is g_z = u0 + z*u1 with u0, u1 words on mu_h, read on mu_n as g_z(x^2).  A scalar z is
EXCESS at agreement t if some P = e(X^2) + X*o(X^2) of degree < 2*kappa with o != 0 agrees
with g_z(x^2) on at least t points of mu_n.  Put j = h + kappa - t.

Part A (theorem check, kappa = 1).  The written theorem
(docs/research/proximity-gap/tower-one-fold-conjugate-collinearity.md) says: if
8*kappa + 3*j <= h + 6, then for any three excess scalars z1, z2, z3 with explaining polynomials
P1, P2, P3 there are conjugations P_i -> P_i(-X) after which
(z2 - z3) P1 + (z3 - z1) P2 + (z1 - z2) P3 = 0.  For kappa = 1 the explaining polynomials are
a + c*X with c != 0.  The script builds planted even lines with up to 2*j excess scalars per
conjugacy class and random even lines, finds ALL explaining polynomials of ALL scalars
exhaustively, and asserts the conclusion for every triple (for lines with more than 40 excess
scalars, which are the jointly explained ones, for 20000 sampled triples).  It also asserts the
count bound:
the number of excess scalars is at most 2*(n - t + 1) unless the pair (u0, u1) has a joint
explanation on a set of size >= t.  With --beyond it repeats the search below the band
(larger j) and reports whether the conclusion still holds there (no assertion).

Part C (sharpness, kappa = 2).  Builds even lines on which the number of excess scalars of one
class with witness not inside the joint agreement set G equals the bound n - |G|.

Part B (no-go check).  For f = X^(k+2) + a*X^(k+1) + b*X^k on mu_n, the list at agreement k + 2
is the set of (k+2)-subsets S with e1(S) = -a, e2(S) = b.  Scaling the odd part of f by a
constant c (the map f_e + X f_o -> f_e + c X f_o) permutes the constant folds f_e + alpha f_o
and fixes the interleaved word (f_e, f_o) up to a diagonal scaling, but sends the list to the
class (e1, e2) = (-c*a, b).  The script prints, for each p, the largest and smallest class
sizes along such an orbit.

Everything is exact integer arithmetic; random choices use the given seed.
"""
import argparse
import itertools
import random
import sys


def elt_of_order(p, n):
    assert (p - 1) % n == 0
    for g in range(2, p):
        h = pow(g, (p - 1) // n, p)
        if pow(h, n // 2, p) == p - 1:
            return h
    raise ValueError


def explaining_lines(gz, xs, h, p, t):
    """All (a, c) with c != 0 such that a + c*x = gz[y] on >= t points x of mu_n (kappa = 1).

    xs[i], i < 2h, with xs[i + h] = -xs[i]; the base index of i is i % h.  An explaining line
    with c != 0 uses at most one point per fibre, so it misses at most h - t fibres and hence
    contains two points from the first h - t + 2 fibres."""
    out = {}
    m = min(h, h - t + 2)
    pts = [(i, s) for i in range(m) for s in (0, 1)]
    for (i1, s1), (i2, s2) in itertools.combinations(pts, 2):
        if i1 == i2:
            continue
        x1, x2 = xs[i1 + s1 * h], xs[i2 + s2 * h]
        c = (gz[i1] - gz[i2]) * pow(x1 - x2, p - 2, p) % p
        if c == 0:
            continue
        a = (gz[i1] - c * x1) % p
        if (a, c) in out:
            continue
        S = frozenset(i for i in range(2 * h) if (a + c * xs[i]) % p == gz[i % h])
        if len(S) >= t:
            out[(a, c)] = S
    return out


def planted_line(p, h, xs, j, rng, both_signs):
    """u0, u1 on mu_h: joint agreement with (Q0, Q1) on h - j section points; each remaining
    base point is given to one scalar (or to two scalars, one per square root)."""
    q0 = (rng.randrange(p), rng.randrange(1, p))
    q1 = (rng.randrange(p), rng.randrange(1, p))
    ev = lambda q, x: (q[0] + q[1] * x) % p
    sec = [i + h * rng.randrange(2) for i in range(h)]
    order = list(range(h))
    rng.shuffle(order)
    free = order[:j]
    u0, u1 = [0] * h, [0] * h
    for i in range(h):
        u0[i], u1[i] = ev(q0, xs[sec[i]]), ev(q1, xs[sec[i]])
    planted = set()
    for i in free:
        x = xs[sec[i]]
        z = rng.randrange(p)
        if both_signs:
            z2 = rng.choice([w for w in range(p) if w != z])
            # u0 + z u1 = Q0(x) + z Q1(x),  u0 + z2 u1 = Q0(-x) + z2 Q1(-x)
            r1 = (ev(q0, x) + z * ev(q1, x)) % p
            r2 = (ev(q0, p - x) + z2 * ev(q1, p - x)) % p
            b = (r1 - r2) * pow(z - z2, p - 2, p) % p
            u1[i], u0[i] = b, (r1 - z * b) % p
            planted.update((z, z2))
        else:
            b = rng.choice([w for w in range(p) if w != ev(q1, x)])
            u1[i], u0[i] = b, (ev(q0, x) + z * ev(q1, x) - z * b) % p
            planted.add(z)
    return u0, u1, planted


def conj_collinear(z, P, p):
    """P[i] = (a_i, c_i); is there a choice of signs with sum w_i (a_i, +-c_i) = 0 ?"""
    w = [(z[1] - z[2]) % p, (z[2] - z[0]) % p, (z[0] - z[1]) % p]
    if sum(wi * Pi[0] for wi, Pi in zip(w, P)) % p:
        return False
    return any((w[0] * P[0][1] + s2 * w[1] * P[1][1] + s3 * w[2] * P[2][1]) % p == 0
               for s2 in (1, -1) for s3 in (1, -1))


def analyse(u0, u1, xs, h, p, t):
    exc = {}
    for z in range(p):
        gz = [(a + z * b) % p for a, b in zip(u0, u1)]
        L = explaining_lines(gz, xs, h, p, t)
        if L:
            exc[z] = L
    ok = True
    ntrip = 0
    keys = sorted(exc)
    if len(keys) > 40:
        # jointly explained line (about p excess scalars): check 20000 sampled triples
        r = random.Random(len(keys) * 1000003 + p)
        triples = [tuple(sorted(r.sample(keys, 3))) for _ in range(20000)]
    else:
        triples = itertools.combinations(keys, 3)
    for zs in triples:
        for Ps in itertools.product(*(exc[z] for z in zs)):
            ntrip += 1
            if not conj_collinear(zs, Ps, p):
                ok = False
    return exc, ntrip, ok


def joint_explained(u0, u1, exc, xs, h, p, t):
    """Largest joint agreement of (u0, u1)(x^2) with a pair of cover lines through two of the
    explaining polynomials (up to conjugation)."""
    best = 0
    zs = sorted(exc)
    for z1, z2 in itertools.combinations(zs[:6], 2):
        for (a1, c1) in exc[z1]:
            for (a2, c2) in exc[z2]:
                for s in (1, -1):
                    inv = pow(z1 - z2, p - 2, p)
                    q1 = ((a1 - a2) * inv % p, (c1 - s * c2) * inv % p)
                    q0 = ((a1 - z1 * q1[0]) % p, (c1 - z1 * q1[1]) % p)
                    G = sum(1 for i in range(2 * h)
                            if (q0[0] + q0[1] * xs[i]) % p == u0[i % h]
                            and (q1[0] + q1[1] * xs[i]) % p == u1[i % h])
                    best = max(best, G)
    return best


def part_a(p, n, rng, trials, beyond):
    h, kappa = n // 2, 1
    g = elt_of_order(p, n)
    xs = [pow(g, i, p) for i in range(n)]
    jmax = (h + 6 - 8 * kappa) // 3
    js = list(range(1, jmax + 1)) + (list(range(jmax + 1, min(h - 2, jmax + 4))) if beyond else [])
    for j in js:
        t = h + kappa - j
        inband = j <= jmax
        tot_tr, maxexc, bad, lines = 0, 0, 0, 0
        for trial in range(trials):
            for mode in ("one", "two", "random"):
                if mode == "random":
                    u0 = [rng.randrange(p) for _ in range(h)]
                    u1 = [rng.randrange(p) for _ in range(h)]
                else:
                    u0, u1, _ = planted_line(p, h, xs, j, rng, mode == "two")
                exc, ntrip, ok = analyse(u0, u1, xs, h, p, t)
                lines += 1
                tot_tr += ntrip
                if not ok:
                    bad += 1
                if inband:
                    assert ok, f"conjugate collinearity failed in band: p={p} n={n} j={j}"
                    if len(exc) > 2 * (n - t + 1):
                        G = joint_explained(u0, u1, exc, xs, h, p, t)
                        assert G >= t, f"count bound failed: p={p} n={n} j={j} |exc|={len(exc)}"
                    else:
                        maxexc = max(maxexc, len(exc))
        tag = "in band (asserted)" if inband else "below band (reported)"
        print(f"A  p={p} n={n} kappa=1 t={t} j={j} {tag}: lines={lines} triples checked={tot_tr} "
              f"lines violating collinearity={bad} max excess without joint explanation="
              f"{maxexc if inband else 'n/a'} (bound {2 * (n - t + 1)})")
        sys.stdout.flush()


def part_b(p, n, k):
    g = elt_of_order(p, n)
    xs = [pow(g, i, p) for i in range(n)]
    cls = {}
    for S in itertools.combinations(range(n), k + 2):
        e1 = sum(xs[i] for i in S) % p
        e2 = sum(xs[i] * xs[j] for i, j in itertools.combinations(S, 2)) % p
        cls[(e1, e2)] = cls.get((e1, e2), 0) + 1
    # orbits of (e1, e2) -> (c*e1, e2), e1 != 0
    best = None
    for (e1, e2), v in cls.items():
        if e1 == 0:
            continue
        sizes = [cls.get((c * e1 % p, e2), 0) for c in range(1, p)]
        cand = (max(sizes) - min(sizes), max(sizes), min(sizes), e2)
        if best is None or cand > best:
            best = cand
    print(f"B  p={p} n={n} k={k}: {len(cls)} nonempty classes of (e1,e2) out of {p*p}; along one "
          f"orbit of the odd-part scaling (e2={best[3]}) the list size at agreement k+2 ranges "
          f"from {best[2]} to {best[1]}")


def part_c(p, n, j, rng):
    """Sharpness of the per-class count n - |G| (kappa = 2): Q0 = e0(X^2) + X*X^2,
    Q1 = e1(X^2) + X, so Q0 + z*Q1 has odd part X*(X^2 + z); G is a section over t - 1 base
    points; the remaining base points get two scalars each (one per square root)."""
    h, kappa = n // 2, 2
    t = h + kappa - j
    assert 8 * kappa + 3 * j <= h + 6 and t - 1 <= h
    g = elt_of_order(p, n)
    xs = [pow(g, i, p) for i in range(n)]
    e0 = [rng.randrange(p), rng.randrange(p)]
    e1 = [rng.randrange(p), rng.randrange(p)]
    Q0 = lambda x: (e0[0] + e0[1] * x * x + x * x * x) % p
    Q1 = lambda x: (e1[0] + e1[1] * x * x + x) % p
    sec = [i + h * rng.randrange(2) for i in range(h)]
    order = list(range(h))
    rng.shuffle(order)
    gbase, free = order[:t - 1], order[t - 1:]
    u0, u1 = [0] * h, [0] * h
    scal = set()
    for i in gbase:
        u0[i], u1[i] = Q0(xs[sec[i]]), Q1(xs[sec[i]])
        scal.add((-xs[i] * xs[i]) % p)            # z_y = -y: odd part vanishes at y
    for i in free:
        x = xs[sec[i]]
        z, z2 = rng.sample(range(p), 2)
        r1, r2 = (Q0(x) + z * Q1(x)) % p, (Q0(p - x) + z2 * Q1(p - x)) % p
        b = (r1 - r2) * pow(z - z2, p - 2, p) % p
        u1[i], u0[i] = b, (r1 - z * b) % p
        scal.update((z, z2))
    G = sum(1 for i in range(n) if Q0(xs[i]) == u0[i % h] and Q1(xs[i]) == u1[i % h])
    good = 0
    for z in scal:
        agr = sum(1 for i in range(n) if (Q0(xs[i]) + z * Q1(xs[i])) % p == (u0[i % h] + z * u1[i % h]) % p)
        assert agr >= t
        if agr > G:                               # witness set not contained in G
            good += 1
    print(f"C  p={p} n={n} kappa=2 t={t} j={j}: |G|={G}; excess scalars on the line Q0 + z*Q1 "
          f"with witness not inside G: {good}; bound n - |G| = {n - G}")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--primes", default="97,193,257,449,577")
    ap.add_argument("--n", type=int, default=32)
    ap.add_argument("--trials", type=int, default=6)
    ap.add_argument("--seed", type=int, default=2026121709)
    ap.add_argument("--beyond", action="store_true", help="also probe below the proved band")
    ap.add_argument("--skip-b", action="store_true")
    ap.add_argument("--only-c", action="store_true")
    args = ap.parse_args()
    rng = random.Random(args.seed)
    for p in (97, 193, 449):
        for j in (1, 2):
            part_c(p, 32, j, rng)
    for p in (193, 257, 769):
        for j in (2, 4, 7):
            part_c(p, 64, j, rng)
    if args.only_c:
        return
    for p in [int(s) for s in args.primes.split(",")]:
        if (p - 1) % args.n:
            print(f"skip p={p}: n does not divide p-1")
            continue
        part_a(p, args.n, rng, args.trials, args.beyond)
    if not args.skip_b:
        for p in (17, 97, 193, 257):
            part_b(p, 16, 4)


if __name__ == "__main__":
    main()
