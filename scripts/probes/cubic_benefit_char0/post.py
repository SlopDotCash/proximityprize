"""Post-process cbsearch HIT lines: reconstruct the map over F_p, gcd-reduce, recount all grid
roots, canonicalise up to the affine group and fibre permutations, and certify each class in
characteristic 0 (cb_lib.char0_rank: rank at every Galois conjugate modulo a prime > 2H).

usage: python3 post.py n m p g file1 [file2 ...]   (p, g = search prime and root of order n)
prints, for each exact reduced degree m', the char-0 classes sorted by r.
"""
import sys, random, json
from cb_lib import *

def mask_to_list(h, n):
    x = int(h, 16)
    return [i for i in range(n) if x >> i & 1]


def process(n, m, p, g, files, verbose=True):
    pts = [pow(g, i, p) for i in range(n)]
    seen = {}
    rawhits = 0
    for fn in files:
        for line in open(fn):
            if not line.startswith("HIT"):
                continue
            rawhits += 1
            parts = line.split()
            if len(parts) != 7:
                raise ValueError(f"{fn}: malformed HIT line: {line.strip()!r}")
            _, a1, a2, h, m1, m2, m3 = parts
            S1, S2, S3 = mask_to_list(m1, n), mask_to_list(m2, n), mask_to_list(m3, n)
            key0 = (tuple(S1), tuple(S2), tuple(S3))
            if key0 in seen:
                continue
            rows = config_rows(S1, S2, S3, m, n, g, p)
            ker = kernel_mod(rows, 2 * m + 2, p)
            if not ker:
                seen[key0] = None
                continue
            vec = [0] * (2 * m + 2)
            for b in ker:
                c = random.randrange(1, p)
                vec = [(x + c * y) % p for x, y in zip(vec, b)]
            Pc, Qc = vec[:m + 1], vec[m + 1:]
            mr, T1, T2, T3 = reduce_pair(Pc, Qc, n, g, p)
            seen[key0] = (mr, T1, T2, T3)
    classes = {}
    for v in seen.values():
        if v is None:
            continue
        mr, T1, T2, T3 = v
        key = canon_config(T1, T2, T3, n)
        if key not in classes:
            classes[key] = mr
    out = {}
    for key, mr in classes.items():
        S1, S2, S3 = key
        r = len(S1) + len(S2) + len(S3)
        ok = char0_valid(list(S1), list(S2), list(S3), mr, n)
        out.setdefault(mr, []).append((r, ok, key))
    if verbose:
        print(f"n={n} m={m}: raw hits {rawhits}, distinct point-set hits {len(seen)}, classes {len(classes)}")
        for mr in sorted(out):
            lst = sorted(out[mr], key=lambda z: -z[0])
            c0 = [z for z in lst if z[1]]
            fp = [z for z in lst if not z[1]]
            R = max([z[0] for z in c0], default=None)
            print(f"  m'={mr}: char0 classes {len(c0)} (max r {R}; benefit {None if R is None else R-2*mr}; "
                  f"score {None if R is None else 2*R-3*mr}; F={F_full(n, mr)}), F_p-only classes {len(fp)} "
                  f"(max r {max([z[0] for z in fp], default=None)})")
            for z in c0[:6]:
                print("     ", z[0], [list(s) for s in z[2]])
    return out


if __name__ == "__main__":
    # Refuse parameters under which no class can be certified: no
    # input file printed "classes 0" for a search that never ran, a
    # composite p has no F_p arithmetic, and a g whose order is not
    # exactly n makes the grid points repeat.
    if len(sys.argv) < 6:
        sys.exit("usage: post.py n m p g file1 [file2 ...]")
    try:
        n, m, p, g = map(int, sys.argv[1:5])
    except ValueError:
        sys.exit(f"n, m, p and g must be integers, got {sys.argv[1:5]!r}")
    if n < 2 or m < 0:
        sys.exit(f"need n >= 2 and m >= 0, got n={n} m={m}")
    def is_prime(v):
        if v < 2:
            return False
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if v % q == 0:
                return v == q
        d, r = v - 1, 0
        while d % 2 == 0:
            d //= 2; r += 1
        for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
            x = pow(a, d, v)
            if x in (1, v - 1):
                continue
            for _ in range(r - 1):
                x = x * x % v
                if x == v - 1:
                    break
            else:
                return False
        return True
    if not is_prime(p):
        sys.exit(f"p must be prime for the F_p arithmetic, got {p}")
    factors, rest, q = [], n, 2
    while q * q <= rest:
        if rest % q == 0:
            factors.append(q)
            while rest % q == 0:
                rest //= q
        q += 1
    if rest > 1:
        factors.append(rest)
    if pow(g, n, p) != 1 or any(pow(g, n // f, p) == 1 for f in factors):
        sys.exit(f"g must have exact order n in F_p, got g={g} n={n} p={p}")
    import os
    for fn in sys.argv[5:]:
        if not os.path.isfile(fn):
            sys.exit(f"cannot read input file: {fn}")
    try:
        process(n, m, p, g, sys.argv[5:])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
