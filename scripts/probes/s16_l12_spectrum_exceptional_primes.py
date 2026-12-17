#!/usr/bin/env python3
"""S16 lane 12: exact exceptional-prime sets for signed relations on mu_{2h}, 2h = 16, 32, 64.

For n = 2h a power of two and a prime p = 1 (mod n), let g be an element of order n in F_p, so
g^h = -1 and every n-th root of unity is +-g^i with 0 <= i < h.  A signed relation is a nonzero
integer vector delta in Z^h with sum_i delta_i g^i = 0.  Its norm

    N(delta) = Res(sum_i delta_i x^i, x^h + 1) = prod over the h roots zeta of delta(zeta)

is a positive integer (the zeta^i, i < h, are a Z-basis of Z[zeta]), N(delta) <= (|delta|_2^2)^(h/2),
and for p = 1 (mod n):   p | N(delta)   <=>   delta(g) = 0 for some order-n element g of F_p.

Two families of delta are classified exactly here.

  FOUR  (l1-norm 2 or 4, any entries): the nontrivial solutions of a + b = c + d in mu_n, i.e.
        the failures of SidonModNeg(mu_n), i.e. the failures of PhiWindowInjective g n (in-tree:
        phiWindowInjective_iff_sidonModNeg_rootsFinset).  This includes the vectors 3 e_i +- e_j
        (a + a = c - a, i.e. 3 in mu_n).  The set of primes is A_n.
  SIX   (l1-norm 2, 4 or 6, entries in {-2..2}): all differences of two weight-{1,3} signed data
        on h antipodal classes, i.e. the collisions of spectrumVal on spectrumData h {1,3}.  The
        set of primes is E_n.  (The vectors 3 e_i +- e_j are not such differences.)

The difference set of the weight-{1,3} data is exactly
    { delta in {-2..2}^h, delta != 0 : l1(delta) in {2,4,6} },
checked against direct enumeration for h = 8.  Norms are invariant under delta -> -delta and
under multiplication by x (negacyclic shift), so only vectors with delta_0 > 0 are enumerated.

Checks: h = 8 reproduces the 34-prime set of probe_order16_weight13_spectrum.py; A_n and E_n are
compared with direct brute force in F_p for every prime p = 1 (mod n) below a cutoff.

Usage:  s16_l12_spectrum_exceptional_primes.py [--h 8,16,32] [--brute 200000]
"""
import argparse
import itertools
import sys
import time

import numpy as np
from sympy import factorint, isprime, primerange


def ladder_norm(C):
    """Rows of C are coefficient vectors modulo x^m + 1 (m a power of two); returns the norms."""
    C = C.astype(np.int64)
    while C.shape[1] > 1:
        m = C.shape[1]
        q = m // 2
        E = C[:, 0::2]
        O = C[:, 1::2]
        E2 = np.zeros((C.shape[0], q), dtype=np.int64)
        O2 = np.zeros((C.shape[0], q), dtype=np.int64)
        for i in range(q):
            for j in range(q):
                k = i + j
                if k < q:
                    E2[:, k] += E[:, i] * E[:, j]
                    O2[:, k] += O[:, i] * O[:, j]
                else:
                    E2[:, k - q] -= E[:, i] * E[:, j]
                    O2[:, k - q] -= O[:, i] * O[:, j]
        D = E2.copy()
        D[:, 0] += O2[:, q - 1]
        D[:, 1:] -= O2[:, : q - 1]
        C = D
    return C[:, 0]


def exact_norm(row):
    """The same ladder with Python integers (overflow check for the int64 version)."""
    c = [int(x) for x in row]
    while len(c) > 1:
        q = len(c) // 2
        E, O = c[0::2], c[1::2]
        E2, O2 = [0] * q, [0] * q
        for i in range(q):
            for j in range(q):
                k = i + j
                sg = 1 if k < q else -1
                E2[k % q] += sg * E[i] * E[j]
                O2[k % q] += sg * O[i] * O[j]
        c = [E2[0] + O2[q - 1]] + [E2[k] - O2[k - 1] for k in range(1, q)]
    return c[0]


def enumerate_norms(h):
    """Distinct norms of the difference vectors, split by l1-norm (2, 4, 6).  Returns
    ({l1: set of norms}, number of vectors enumerated with delta_0 > 0)."""
    out = {2: set(), 4: set(), 6: set(), 31: set()}
    count = 0
    # the Sidon-only vectors 3 e_0 +- e_j (key 31)
    D = np.zeros((2 * (h - 1), h), dtype=np.int64)
    D[:, 0] = 3
    for j in range(1, h):
        D[2 * (j - 1), j] = 1
        D[2 * (j - 1) + 1, j] = -1
    out[31].update(ladder_norm(D).tolist())
    count += D.shape[0]
    # (t, s): t entries of absolute value 2, s entries of absolute value 1, 2t + s in {2,4,6}
    for t, s in [(0, 2), (1, 0), (0, 4), (1, 2), (2, 0), (0, 6), (1, 4), (2, 2), (3, 0)]:
        k = t + s
        l1 = 2 * t + s
        rest = np.array(list(itertools.combinations(range(1, h), k - 1)), dtype=np.int64)
        if k == 1:
            rest = np.zeros((1, 0), dtype=np.int64)
        M = rest.shape[0]
        if M == 0:
            continue
        pos = np.concatenate([np.zeros((M, 1), dtype=np.int64), rest], axis=1)
        rows = np.arange(M)[:, None]
        for twos in itertools.combinations(range(k), t):
            mag = [2 if i in twos else 1 for i in range(k)]
            for signs in itertools.product([1, -1], repeat=k - 1):
                vals = np.array([mag[0]] + [mag[i + 1] * signs[i] for i in range(k - 1)],
                                dtype=np.int64)
                for lo in range(0, M, 200000):
                    hi = min(M, lo + 200000)
                    D = np.zeros((hi - lo, h), dtype=np.int64)
                    D[rows[: hi - lo], pos[lo:hi]] = vals
                    nm = ladder_norm(D)
                    assert (nm > 0).all()
                    for r in range(0, hi - lo, max(1, (hi - lo) // 3)):
                        assert exact_norm(D[r]) == int(nm[r])
                    out[l1].update(np.unique(nm).tolist())
                    count += hi - lo
    return out, count


def direct_difference_check(h):
    """h = 8: the difference set of the weight-{1,3} data is the l1 in {2,4,6} box set."""
    data = []
    for w in (1, 3):
        for U in itertools.combinations(range(h), w):
            for sg in itertools.product([1, -1], repeat=w):
                v = [0] * h
                for i, e in zip(U, sg):
                    v[i] = e
                data.append(tuple(v))
    diffs = set()
    for v in data:
        for w in data:
            if v != w:
                diffs.add(tuple(a - b for a, b in zip(v, w)))
    box = set()
    for d in itertools.product(range(-2, 3), repeat=h):
        if any(d) and sum(abs(x) for x in d) in (2, 4, 6):
            box.add(d)
    return len(data), diffs == box, len(box)


def split_primes(norms, n):
    """Primes p = 1 (mod n) dividing some norm, with full factorization of every norm."""
    ps = set()
    for idx, v in enumerate(sorted(norms)):
        v = int(v)
        for q in ps:                      # strip primes already found
            while v % q == 0:
                v //= q
        for q in factorint(v):
            assert isprime(q)
            if q % n == 1:
                ps.add(int(q))
        if idx % 20000 == 0:
            print(f"  factored {idx}/{len(norms)}", file=sys.stderr, flush=True)
    return ps


def order_n_element(p, n):
    for a in range(2, p):
        g = pow(a, (p - 1) // n, p)
        if pow(g, n // 2, p) == p - 1:
            return g
    raise RuntimeError


def brute_sidon_fails(p, n):
    """Direct: PhiWindowInjective fails, i.e. (g^r - 1)^n repeats for 1 <= r <= n/2."""
    g = order_n_element(p, n)
    seen = set()
    x = 1
    for _ in range(n // 2):
        x = x * g % p
        v = pow(x - 1, n, p)
        if v in seen:
            return True
        seen.add(v)
    return False


def brute_spectrum_fails(p, h):
    """Direct: the weight-{1,3} signed sums on h classes collide in F_p."""
    g = order_n_element(p, 2 * h)
    pw = [pow(g, i, p) for i in range(h)]
    seen = set()
    for i in range(h):
        for e in (pw[i], p - pw[i]):
            if e in seen:
                return True
            seen.add(e)
    for a, b, c in itertools.combinations(range(h), 3):
        for sa in (pw[a], p - pw[a]):
            for sb in (pw[b], p - pw[b]):
                for sc in (pw[c], p - pw[c]):
                    e = (sa + sb + sc) % p
                    if e in seen:
                        return True
                    seen.add(e)
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--h", default="8,16,32")
    ap.add_argument("--brute", type=int, default=200000)
    args = ap.parse_args()
    ok = True
    nd, same, nbox = direct_difference_check(8)
    print(f"h=8 difference-set check: data={nd} box_vectors={nbox} equal={same}")
    ok &= same and nd == 464
    for h in [int(x) for x in args.h.split(",")]:
        n = 2 * h
        t0 = time.time()
        norms, count = enumerate_norms(h)
        four = norms[2] | norms[4] | norms[31]
        six = norms[2] | norms[4] | norms[6]
        print(f"\n== n={n} (h={h}) ==")
        print(f"vectors enumerated (delta_0 > 0): {count}")
        print(f"distinct norms: l1=2:{len(norms[2])} l1=4:{len(norms[4])} l1=6:{len(norms[6])} 3e+-e:{len(norms[31])} "
              f"max four={max(four)} max six={max(six)}")
        print(f"norm bounds: four <= 10^(h/2) = {10 ** (h // 2)}, six <= 12^(h/2) = {12 ** (h // 2)}")
        ok &= max(four) <= 10 ** (h // 2) and max(six) <= 12 ** (h // 2)
        A = sorted(split_primes(four, n))
        E = sorted(split_primes(six, n))
        print(f"A_{n} subset of E_{n}: {set(A) <= set(E)}")
        print(f"A_{n} (SidonModNeg / PhiWindowInjective fails): count={len(A)}"
              + (f" min={A[0]} max={A[-1]}" if A else ""))
        print(f"E_{n} (weight-{{1,3}} spectrum collides):       count={len(E)}"
              + (f" min={E[0]} max={E[-1]}" if E else ""))
        print(f"A_{n} = {A}")
        if len(E) <= 400:
            print(f"E_{n} = {E}")
        else:
            print(f"E_{n} first 40 = {E[:40]}\nE_{n} last 20 = {E[-20:]}")
        import hashlib
        print(f"A_{n} sha256(json) = {hashlib.sha256(repr(A).encode()).hexdigest()}")
        print(f"E_{n} sha256(json) = {hashlib.sha256(repr(E).encode()).hexdigest()}")
        # brute-force cross-check below the cutoff
        cut_s = args.brute
        primes = [p for p in primerange(3, cut_s + 1) if p % n == 1]
        bad = [p for p in primes if brute_sidon_fails(p, n)]
        expect = [p for p in A if p <= cut_s]
        print(f"brute Sidon check, primes = 1 mod {n} up to {cut_s}: {len(primes)} primes, "
              f"{len(bad)} failing, matches A_{n}: {bad == expect}")
        ok &= bad == expect
        if h <= 16:
            cut_e = args.brute if h == 16 else 20000
            primes = [p for p in primerange(3, cut_e + 1) if p % n == 1]
            bad = [p for p in primes if brute_spectrum_fails(p, h)]
            expect = [p for p in E if p <= cut_e]
            inj_hi = [p for p in primes if p > 4512 and p not in set(bad)]
            print(f"brute spectrum check, primes = 1 mod {n} up to {cut_e}: {len(primes)} primes, "
                  f"{len(bad)} colliding, matches E_{n}: {bad == expect}")
            if h == 16:
                tot = len([p for p in primes if p > 4512])
                print(f"census window (4512, {cut_e}]: {len(inj_hi)} of {tot} primes injective")
            ok &= bad == expect
        spot = all(brute_sidon_fails(p, n) for p in A)
        print(f"direct check: every member of A_{n} fails PhiWindowInjective in F_p: {spot}")
        three = [p for p in A if pow(3, n, p) == 1]
        print(f"members of A_{n} with 3 in mu_{n}: {three}")
        ok &= spot
        if h <= 16:
            spot = all(brute_spectrum_fails(p, h) for p in E[-8:])
            nb = [p for p in primerange(E[-1] + 1, E[-1] + 200000) if p % n == 1][:8]
            spot2 = not any(brute_spectrum_fails(p, h) for p in nb)
            print(f"spot check: 8 largest members of E_{n} collide directly: {spot}; "
                  f"next 8 primes = 1 mod {n} above max E_{n} are injective: {spot2}")
            ok &= spot and spot2
        print(f"primes = 1 mod {n} above max A_{n} are all Sidon; above max E_{n} all injective")
        print(f"elapsed {time.time() - t0:.1f}s")
        sys.stdout.flush()
    print("\nPASS" if ok else "\nFAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
