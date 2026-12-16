"""Post-process cbsearch HIT lines: reconstruct the map over F_p, gcd-reduce, recount all grid
roots, canonicalise up to the affine group and fibre permutations, and certify each class in
characteristic 0 (cb_lib.char0_rank: rank at every Galois conjugate modulo a prime > 2H).

usage: python3 post.py n m p g file1 [file2 ...]   (p, g = search prime and root of order n)
prints, for each exact reduced degree m', the char-0 classes sorted by r.
"""
import sys, random, json
from cb_lib import *

def validate_map_inputs(argv, command):
    """Check numerical CBB inputs before importing NumPy."""
    import os
    if len(argv) < 3:
        sys.exit(f"usage: {command} N M FILE [FILE ...]")
    try:
        n, m = int(argv[0]), int(argv[1])
    except ValueError:
        sys.exit("N and M must be integers")
    if n < 2 or n > 2**27 or n & (n - 1) or m < 0:
        sys.exit("N must be a power of two in [2, 2^27] and M non-negative")
    seen = set()
    for path in argv[2:]:
        try:
            info = os.stat(path)
        except OSError as error:
            sys.exit(f"cannot read {path}: {error}")
        if not os.path.isfile(path) or not info.st_size:
            sys.exit(f"input file is missing or empty: {path}")
        key = (info.st_dev, info.st_ino)
        if key in seen:
            sys.exit(f"input file repeated: {path}")
        seen.add(key)
    return n, m, argv[2:]


def mask_to_list(h, n):
    x = int(h, 16)
    if x < 0 or x.bit_length() > n:
        raise ValueError(f"mask must use only bits below {n}: {h!r}")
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
            if len(parts) != 7 or parts[0] != "HIT":
                raise ValueError(f"{fn}: malformed HIT line: {line.strip()!r}")
            _, a1, a2, h, m1, m2, m3 = parts
            S1, S2, S3 = mask_to_list(m1, n), mask_to_list(m2, n), mask_to_list(m3, n)
            if ((len(S1), len(S2), len(S3)) != (int(a1), int(a2), int(h))
                    or len(set(S1 + S2 + S3)) != len(S1 + S2 + S3)
                    or not (S1 or S2 or S3)):
                raise ValueError(f"{fn}: HIT requires disjoint masks of the declared sizes")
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
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:5]):
        sys.exit("usage: post.py n m p g file1 [file2 ...]")
    try:
        n, m, p, g = map(int, sys.argv[1:5])
    except ValueError:
        sys.exit(f"n, m, p and g must be integers, got {sys.argv[1:5]!r}")
    # char0_rank enumerates odd exponents as all Galois conjugates.
    if n < 2 or n & (n - 1) or m < 0:
        sys.exit(f"need power-of-two n >= 2 and m >= 0, got n={n} m={m}")
    if p >= 2**64 or not is_probable_prime(p):
        sys.exit(f"need a prime p < 2^64 for F_p arithmetic, got {p}")
    if pow(g, n, p) != 1 or pow(g, n // 2, p) == 1:
        sys.exit(f"g must have exact order n in F_p, got g={g} n={n} p={p}")
    import os
    for fn in sys.argv[5:]:
        if not os.path.isfile(fn):
            sys.exit(f"cannot read input file: {fn}")
    try:
        process(n, m, p, g, sys.argv[5:])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
