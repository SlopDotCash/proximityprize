"""Check the triple-block anchored family behind AnchoredHalfRateSponsorList.lean.

Quotient level 256 at rate 1/2: root sets T of 129 exponents in [1, 255] minus {128}
(the labels zeta^j of mu_256 other than 1 and -1).  The exponents are split into the
root pair {64, 192} and 42 blocks {2c, 256-2c, c, 256-c, 128-c, 128+c}, one for each
c < 64 with 2-adic valuation 0, 2 or 4.  A block takes one of ten local states: one
exponent from each of its three inverse pairs (8 orientations), the two child pairs
(plus), or the parent pair (minus).  The root takes one of its two exponents.

Checks:
  1. the 254 exponents are distinct and are exactly [1,255] minus {128};
  2. the number of members with |T| = 129 (2 * [x^44] (1 + 8x + x^2)^42) is
     217086736916601413743052182360046649429240 > 512 * (2^128 - 1);
  3. in F_p with a primitive 512-th root omega (iota = omega^128), the signed weight
     product prod_{j in T} iota*(omega^-j - omega^j) is the same for random members,
     and the locator value prod (1 - omega^(2j)) is a function of sum(T) mod 512;
  4. on mu_256 minus {-1} the candidate words (X^129 + c - L_T(X))/X have degree < 128
     and agree with the common received word on T and at the anchor 1 (130 points).

Run with: timeout 600 nice -n 10 python3 scripts/probes/probe_anchored_half_rate_sponsor_list.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import random
from functools import lru_cache

M = 256
BLOCKS = [c for c in range(1, 64) if (c & -c).bit_length() - 1 in (0, 2, 4)]


def require(cond, msg):
    if not cond:
        raise SystemExit("FAILED: " + msg)


def roles(c):
    return [2 * c, 256 - 2 * c, c, 256 - c, 128 - c, 128 + c]


ALLOWED = [[0, 2, 4], [1, 2, 4], [0, 3, 4], [1, 3, 4], [0, 2, 5], [1, 2, 5], [0, 3, 5],
           [1, 3, 5], [2, 3, 4, 5], [0, 1]]
WT = [1, 1, 1, 1, 1, 1, 1, 1, 2, 0]


def member(b, f):
    T = {192 if b else 64}
    for c, x in zip(BLOCKS, f):
        r = roles(c)
        T.update(r[k] for k in ALLOWED[x])
    return T


def check_partition():
    require(len(BLOCKS) == 42, "42 blocks")
    allexp = [64, 192] + [e for c in BLOCKS for e in roles(c)]
    require(len(allexp) == 254 and len(set(allexp)) == 254, "distinct exponents")
    require(set(allexp) == set(range(1, 256)) - {128}, "exact cover of ordinary exponents")
    require(sorted(BLOCKS) == BLOCKS, "block order")
    print("partition: 254 ordinary exponents = root pair + 42 blocks of 6")


def check_count():
    row = [1]
    for _ in range(42):
        new = [0] * (len(row) + 2)
        for d, v in enumerate(row):
            new[d] += v
            new[d + 1] += 8 * v
            new[d + 2] += v
        row = new
    total = 2 * row[44]
    require(total == 217086736916601413743052182360046649429240, "exact family count")
    require(total > 512 * (2**128 - 1), "count exceeds 512 * (2^128 - 1)")
    # independent closed form: a minus blocks, a+2 plus blocks
    from math import comb
    closed = 2 * sum(comb(42, a) * comb(42 - a, a + 2) * 8 ** (40 - 2 * a) for a in range(21))
    require(closed == total, "closed form agrees with DP")
    # brute-force the recursion on a small number of blocks
    from itertools import product
    for K in range(1, 5):
        for d in range(2 * K + 1):
            brute = sum(1 for f in product(range(10), repeat=K) if sum(WT[x] for x in f) == d)
            r = [1]
            for _ in range(K):
                n2 = [0] * (len(r) + 2)
                for e, v in enumerate(r):
                    n2[e] += v
                    n2[e + 1] += 8 * v
                    n2[e + 2] += v
                r = n2
            require(brute == r[d], "DP recursion on small K")
    print(f"count: {total} = 2^{total.bit_length() - 1}+, exceeds 512*(2^128-1)")
    return total


def primitive_root_512(p):
    require((p - 1) % 512 == 0, "512 | p-1")
    for a in range(2, 10**6):
        w = pow(a, (p - 1) // 512, p)
        if pow(w, 256, p) == p - 1:
            return w
    raise SystemExit("no root")


def weight(iota, x, p):
    return iota * (pow(x, -1, p) - x) % p


def check_field(p, samples=200, seed=1):
    rng = random.Random(seed)
    omega = primitive_root_512(p)
    iota = pow(omega, 128, p)
    require(iota * iota % p == p - 1, "iota^2 = -1")
    K = weight(iota, pow(omega, 64, p), p)
    for c in BLOCKS:
        K = K * pow(weight(iota, pow(omega, 2 * c, p), p), 2, p) % p
    seen = {}
    for _ in range(samples):
        b = rng.randrange(2)
        f = [rng.randrange(10) for _ in range(42)]
        T = member(b, f)
        require(len(T) == 85 + sum(WT[x] for x in f), "cardinality formula")
        require(0 not in T and 128 not in T, "avoids 1 and -1")
        prodw = 1
        for j in T:
            prodw = prodw * weight(iota, pow(omega, j, p), p) % p
        require(prodw == K, "constant signed weight product")
        loc1 = 1
        for j in T:
            loc1 = loc1 * (1 - pow(omega, 2 * j, p)) % p
        r = sum(T)
        pred = pow(-iota % p, len(T), p) * pow(omega, r, p) * K % p
        require(loc1 == pred, "signed locator formula")
        key = (len(T), r % 512)
        if key in seen:
            require(seen[key] == loc1, "locator value depends only on |T| and sum mod 512")
        seen[key] = loc1
    print(f"F_{p}: {samples} random members, constant weight product and locator formula")


def poly_from_roots(roots, p):
    poly = [1]
    for z in roots:
        new = [0] * (len(poly) + 1)
        for i, a in enumerate(poly):
            new[i] = (new[i] - z * a) % p
            new[i + 1] = (new[i + 1] + a) % p
        poly = new
    return poly  # coefficients low -> high


def peval(poly, x, p):
    v = 0
    for a in reversed(poly):
        v = (v * x + a) % p
    return v


def check_base_list(p, trials=12, seed=7):
    """Construct members with |T| = 129 in one class mod 512 and check the base words."""
    rng = random.Random(seed)
    omega = primitive_root_512(p)
    zeta = omega * omega % p
    # sample members with sum(wt) = 44 by rejection on the plus/minus counts
    by_class = {}
    tries = 0
    while tries < 200000 and not any(len(v) >= trials for v in by_class.values()):
        tries += 1
        f = [rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) for _ in range(42)]
        if sum(WT[x] for x in f) != 44:
            continue
        b = rng.randrange(2)
        T = member(b, f)
        by_class.setdefault(sum(T) % 512, []).append(T)
    cls, members = max(by_class.items(), key=lambda kv: len(kv[1]))
    require(len(members) >= 2, "two members in one class")
    labels = [pow(zeta, j, p) for j in range(256)]
    words = []
    for T in members:
        require(len(T) == 129, "size 129")
        roots = [labels[j] for j in T]
        L = poly_from_roots(roots, p)
        c = L[0]
        R = [0] * 130
        R[0] = c
        R[129] = 1
        Q = [(R[i] - L[i]) % p for i in range(130)]
        require(Q[0] == 0 and Q[129] == 0, "constant and leading terms cancel")
        f = Q[1:129]  # divide by X: degree <= 127 < 128
        words.append((T, c, peval(L, 1, p), f))
    cs = {w[1] for w in words}
    vs = {w[2] for w in words}
    require(len(cs) == 1 and len(vs) == 1, "common product and common anchor value in a class")
    c = cs.pop()
    v = vs.pop()
    W = [j for j in range(256) if j != 128]
    center = {}
    for j in W:
        t = labels[j]
        center[j] = (1 + c - v) % p if j == 0 else (pow(t, 128, p) + c * pow(t, -1, p)) % p
    for T, _, _, f in words:
        agree = sum(1 for j in W if peval(f, labels[j], p) == center[j])
        require(agree >= 130, "130 agreements on mu_256 minus {-1}")
    print(f"F_{p}: {len(words)} members of class {cls} give distinct words with >= 130 "
          f"agreements out of 255 (125 errors)")


def main():
    check_partition()
    check_count()
    for p in (7681, 12289, 365375409332725729550921208179070755120141565953):
        check_field(p)
    check_base_list(7681)
    check_base_list(365375409332725729550921208179070755120141565953, trials=6)
    # lifted radius
    n, h = 2**30, 2**22
    errors = n - (129 * h + (h - 1) + h)
    require(errors == 524288001, "lifted radius")
    require(errors == 125 * h + 1, "125 h + 1")
    print(f"lifted: n - (129h + (h-1) + h) = {errors} errors, dimension 128h = {128 * h}")


if __name__ == "__main__":
    main()
