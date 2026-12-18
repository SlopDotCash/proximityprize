#!/usr/bin/env python3
"""Exact one-fold census for pulled-back (even) lines and for the product class.

Part A (bad scalars of an even line).  Fix a prime p, n = 2^a dividing p - 1, and a base
dimension k.  A pair (u0, u1) of words on mu_{n/2} is pulled back along x -> x^2 to the pair
(u0 o sq, u1 o sq) on mu_n.  For every scalar z the script computes exactly

    a_base(z)  = max agreement of u0 + z u1 with RS[mu_{n/2}, k],
    a_cover(z) = max agreement of (u0 + z u1) o sq with RS[mu_n, 2k],

by interpolating through every k-subset (2k-subset) of sites; this is exact whenever the maximum
is at least the dimension, and the value "dimension" is always attained.  For each agreement
threshold t it prints |I_n(t)| = #{z : a_cover(z) >= t}, |I_{n/2}(ceil(t/2))|, and the excess.
The theorem `evenDirectionIncidenceCollapse_of_fullFibres` says the excess is empty for
2t >= n + 2k.  The script asserts this, and asserts the forward inclusion at every t.

Part B (sharpness).  Builds the pair of the written proof: g = g0(X^2) + X g1(X^2) with g1 of
degree k - 1 split over mu_{n/2}, v(y) = g(s(y)) for a section s of squaring, u0 = v - z0 u1.
Then a_cover(z0) >= n/2 + k - 1 = (n + 2k)/2 - 1 and the script reports whether z0 is bad for
the base at ceil(t/2).

Part C (product class profile).  Counts the e-subsets T of Z/n with prescribed sum (the product
class, the extremal list at agreement k + 1) by the number e1 of fibres {x, x + n/2} meeting T in
exactly one point.  Field independent.

Everything is exact integer arithmetic; random choices use the given seed.
"""
import argparse
import itertools
import math
import random
import sys

import numpy as np


def prim_root_of_order(p, n):
    assert (p - 1) % n == 0
    for g in range(2, p):
        h = pow(g, (p - 1) // n, p)
        if pow(h, n // 2, p) == p - 1:
            return h
    raise ValueError("no element of order n")


def lagrange_tables(xs, K, p):
    """For every K-subset A of range(len(xs)): matrix M_A[x, j] (values on A -> all sites)."""
    n = len(xs)
    subs = np.array(list(itertools.combinations(range(n), K)), dtype=np.int64)
    X = np.array(xs, dtype=np.int64)
    XA = X[subs]                                   # (S, K)
    S = subs.shape[0]
    M = np.ones((S, n, K), dtype=np.int64)
    inv = np.array([0] + [pow(i, p - 2, p) for i in range(1, p)], dtype=np.int64)
    for j in range(K):
        for b in range(K):
            if b == j:
                continue
            num = (X[None, :] - XA[:, b][:, None]) % p            # (S, n)
            den = (XA[:, j] - XA[:, b]) % p                       # (S,)
            M[:, :, j] = M[:, :, j] * num % p * inv[den][:, None] % p
    return subs, M, inv


def max_agreement_per_scalar(U0, U1, subs, M, inv, p):
    """a(z) for all z: max over K-subset interpolants of the agreement with U0 + z U1."""
    U0 = np.array(U0, dtype=np.int64)
    U1 = np.array(U1, dtype=np.int64)
    S, n, K = M.shape
    c0 = np.zeros((S, n), dtype=np.int64)
    c1 = np.zeros((S, n), dtype=np.int64)
    for j in range(K):
        c0 = (c0 + M[:, :, j] * U0[subs[:, j]][:, None]) % p
        c1 = (c1 + M[:, :, j] * U1[subs[:, j]][:, None]) % p
    d0 = (c0 - U0[None, :]) % p
    d1 = (c1 - U1[None, :]) % p
    always = ((d0 == 0) & (d1 == 0)).sum(axis=1)                  # (S,)
    cnt = np.zeros((S, p), dtype=np.int16)
    mask = d1 != 0
    z = (-d0 * inv[d1]) % p
    rows = np.broadcast_to(np.arange(S)[:, None], (S, n))
    np.add.at(cnt, (rows[mask], z[mask]), 1)
    tot = cnt + always[:, None].astype(np.int16)
    return tot.max(axis=0)                                        # (p,)


def part_a(p, n, k, pairs, rng, verbose=True):
    g = prim_root_of_order(p, n)
    xs = [pow(g, i, p) for i in range(n)]
    ys = [pow(g, 2 * i, p) for i in range(n // 2)]                # site i of cover maps to i mod n/2
    subsC, MC, inv = lagrange_tables(xs, 2 * k, p)
    subsB, MB, _ = lagrange_tables(ys, k, p)
    band = (n + 2 * k + 1) // 2                                   # least t with 2t >= n + 2k
    worst = {}
    for _ in range(pairs):
        u0 = [rng.randrange(p) for _ in range(n // 2)]
        u1 = [rng.randrange(p) for _ in range(n // 2)]
        aB = max_agreement_per_scalar(u0, u1, subsB, MB, inv, p)
        U0 = [u0[i % (n // 2)] for i in range(n)]
        U1 = [u1[i % (n // 2)] for i in range(n)]
        aC = max_agreement_per_scalar(U0, U1, subsC, MC, inv, p)
        for t in range(2 * k + 1, n + 1):
            tb = (t + 1) // 2
            up = set(np.nonzero(aC >= t)[0].tolist())
            dn = set(np.nonzero(aB >= tb)[0].tolist()) if tb >= k else set(range(p))
            assert dn <= up, "forward inclusion failed"
            if t >= band:
                assert up == dn, "collapse failed inside the band"
            ex = len(up) - len(dn)
            w = worst.get(t, (0, 0, 0))
            if ex > w[2] or (ex == w[2] and len(up) > w[0]):
                worst[t] = (len(up), len(dn), ex)
    if verbose:
        print(f"A  p={p} n={n} cover dim={2*k} base dim={k} pairs={pairs} band: t >= {band}")
        print("   t  |I_n(t)|  |I_n/2(ceil(t/2))|  excess   (pair with the largest excess)")
        for t in sorted(worst):
            a, b, c = worst[t]
            tag = "band" if t >= band else ""
            if a or b:
                print(f"  {t:3d}  {a:7d}  {b:9d}  {c:10d}  {tag}")
    return worst


def part_b(p, n, k, rng):
    g = prim_root_of_order(p, n)
    xs = [pow(g, i, p) for i in range(n)]
    ys = [pow(g, 2 * i, p) for i in range(n // 2)]
    h = n // 2
    roots = rng.sample(range(h), k - 1)
    g1 = [1]
    for r in roots:                                # multiply by (Y - y_r)
        g1 = [(a - ys[r] * b) % p for a, b in zip([0] + g1, g1 + [0])]
    g0 = [rng.randrange(p) for _ in range(k)]
    ev = lambda c, y: sum(ci * pow(y, i, p) for i, ci in enumerate(c)) % p
    sec = [i if rng.randrange(2) else i + h for i in range(h)]   # a section of squaring
    v = [(ev(g0, ys[i]) + xs[sec[i]] * ev(g1, ys[i])) % p for i in range(h)]
    z0 = rng.randrange(1, p)
    u1 = [rng.randrange(p) for _ in range(h)]
    u0 = [(v[i] - z0 * u1[i]) % p for i in range(h)]
    subsC, MC, inv = lagrange_tables(xs, 2 * k, p)
    subsB, MB, _ = lagrange_tables(ys, k, p)
    aB = max_agreement_per_scalar(u0, u1, subsB, MB, inv, p)
    aC = max_agreement_per_scalar([u0[i % h] for i in range(n)], [u1[i % h] for i in range(n)],
                                  subsC, MC, inv, p)
    t = h + k - 1
    assert aC[z0] >= t
    print(f"B  p={p} n={n} cover dim={2*k}: a_cover(z0)={aC[z0]} (t*={t}=(n+2k)/2-1), "
          f"a_base(z0)={aB[z0]}, needed {(t + 1) // 2}: "
          f"{'z0 is NOT bad downstairs: collapse fails at t*' if aB[z0] < (t + 1) // 2 else 'z0 bad downstairs'}")
    return aB[z0] < (t + 1) // 2


def part_c(n, e):
    """Number of e-subsets of Z/n with sum c, by number e1 of half-occupied antipodal fibres."""
    h = n // 2
    # dp[(size, e1, sum mod n)] over fibres j = 0..h-1 containing residues j and j + h
    dp = {(0, 0, 0): 1}
    for j in range(h):
        nd = {}
        for (s, e1, c), v in dp.items():
            for add, de1, dc in ((0, 0, 0), (1, 1, j), (1, 1, j + h), (2, 0, 2 * j + h)):
                key = (s + add, e1 + de1, (c + dc) % n)
                if key[0] <= e:
                    nd[key] = nd.get(key, 0) + v
        dp = nd
    out = {}
    for (s, e1, c), v in dp.items():
        if s == e:
            out.setdefault(c, {})[e1] = v
    best = max(out, key=lambda c: sum(out[c].values()))
    tot = sum(out[best].values())
    assert sum(sum(d.values()) for d in out.values()) == math.comb(n, e)
    pure = out[best].get(0, 0)
    mean = sum(e1 * v for e1, v in out[best].items()) / tot
    print(f"C  n={n} e={e}: largest product class {tot} (sum {best}); members with no "
          f"half-occupied fibre: {pure}; mean number of half-occupied fibres {mean:.3f} "
          f"of {min(e, n - e)} possible")
    return tot, pure


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override. Seen options are tracked on the parser, not the namespace,
    so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False)
    ap.add_argument("--primes", action=_SingleValueAction, default="17,97,193,257,449,769,1153")
    ap.add_argument("--n", action=_SingleValueAction, type=int, default=16)
    ap.add_argument("--k", action=_SingleValueAction, type=int, default=1, help="base dimension; cover dimension is 2k")
    ap.add_argument("--pairs", action=_SingleValueAction, type=int, default=40)
    ap.add_argument("--seed", action=_SingleValueAction, type=int, default=20261216)
    ap.add_argument("--skip-c", action=_SingleFlagAction)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    for p in [int(s) for s in args.primes.split(",")]:
        if (p - 1) % args.n:
            print(f"skip p={p}: n does not divide p-1")
            continue
        part_a(p, args.n, args.k, args.pairs, rng)
        if args.k >= 1 and args.n // 2 >= args.k:
            part_b(p, args.n, args.k, rng)
        sys.stdout.flush()
    if not args.skip_c:
        for (n, e) in ((16, 7), (16, 11), (16, 13), (32, 15), (32, 23), (32, 27), (64, 31), (64, 47)):
            part_c(n, e)


if __name__ == "__main__":
    main()
