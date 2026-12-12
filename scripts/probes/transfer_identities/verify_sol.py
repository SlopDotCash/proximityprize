"""Independent exact check of SOL lines (from mitm_inv / other searches).

usage: python3 verify_sol.py N d p solfile [max]
For each line 'SOL A B C ...' (hex exponent masks w.r.t. the generator g = h^((p-1)/N), h the
least primitive root mod p, as in mitm_inv.cpp) check: sizes d, pairwise disjoint, and the
monic locators are linearly dependent over F_p.  Also report the characteristic-0 test,
antipodality, parity-coset membership and e_0, e_inf.
"""
import sys
from pencil_lib import locator_p, mask_to_set, char0_pencil, antipodal, same_parity


def prim_root(p):
    fac, x, q = [], p - 1, 2
    while q * q <= x:
        if x % q == 0:
            fac.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        fac.append(x)
    h = 2
    while any(pow(h, (p - 1) // f, p) == 1 for f in fac):
        h += 1
    return h


def dependent(ZA, ZB, ZC, p):
    d = len(ZA) - 1
    U = [(ZB[k] - ZA[k]) % p for k in range(d + 1)]
    V = [(ZC[k] - ZA[k]) % p for k in range(d + 1)]
    t = max(k for k in range(d) if U[k])
    beta = V[t] * pow(U[t], p - 2, p) % p
    return all((V[k] - beta * U[k]) % p == 0 for k in range(d + 1)), beta


def ram(Zs, d):
    return next(k for k in range(1, d + 1) if len(set(Z[d - k] for Z in Zs)) > 1)


if __name__ == "__main__":
    if not 5 <= len(sys.argv) <= 6:
        sys.exit("usage: verify_sol.py N d p solfile [max]")
    try:
        N, d, p = map(int, sys.argv[1:4])
        mx = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
    except ValueError:
        sys.exit("N, d, p and max must be integers")
    if N < 2 or N % 2 or d < 1 or p <= 1 or (p - 1) % N:
        sys.exit("N must be even and at least 2, d positive, and p a prime "
                 "congruent to 1 mod N")
    if mx < 1:
        sys.exit("max must be positive: a non-positive value verifies nothing")
    try:
        sol_lines = [ln for ln in open(sys.argv[4]) if ln.startswith("SOL")]
    except OSError as error:
        sys.exit(f"cannot read {sys.argv[4]}: {error.strerror or error}")
    if not sol_lines:
        sys.exit(f"{sys.argv[4]}: no SOL lines to verify")
    parsed = []
    for ln in sol_lines:
        tokens = ln.split()
        try:
            masks = tuple(int(x, 16) for x in tokens[1:])
        except ValueError:
            sys.exit(f"malformed SOL line: {ln.strip()!r}")
        if len(masks) != 3 or any(not 0 <= m < (1 << N) for m in masks):
            sys.exit(f"SOL line must have three masks using bits below N: {ln.strip()!r}")
        if any(bin(m).count("1") != d for m in masks):
            sys.exit(f"each fibre mask must have exactly d={d} bits: {ln.strip()!r}")
        if masks[0] & masks[1] or masks[0] & masks[2] or masks[1] & masks[2]:
            sys.exit(f"fibre masks must be disjoint: {ln.strip()!r}")
        parsed.append(masks)
    g = pow(prim_root(p), (p - 1) // N, p)
    pts = [pow(g, i, p) for i in range(N)]
    seen = set()
    cnt = 0
    for masks in parsed:
        key = tuple(sorted(masks))
        if key in seen:
            continue
        seen.add(key)
        S = [mask_to_set(m, N) for m in masks]
        Z = [locator_p([pts[i] for i in s], p) for s in S]
        dep, beta = dependent(*Z, p)
        Zr = [locator_p([pts[(-i) % N] for i in s], p) for s in S]
        c0 = char0_pencil(N, *S) if d <= 24 else None
        print("pencil=%s char0=%s antipodal=%s same_parity=%s e_inf=%d e_0=%d beta=%d  %s" % (
            dep, c0, [antipodal(m, N) for m in masks], [same_parity(m, N) for m in masks],
            ram(Z, d), ram(Zr, d), beta, " ".join(hex(m) for m in masks)))
        cnt += 1
        if cnt >= mx:
            break
