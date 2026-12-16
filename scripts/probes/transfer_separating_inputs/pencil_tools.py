"""Shared exact tools for the separating-input probes (standard library only).

Conventions: n = 2^nu, exponent i <-> point g^i of mu_n in F_p, with g chosen exactly as in
penum.c and transfer_identities/pencil_lib.gen_mu (smallest a with a^((p-1)/n) of order n).
A configuration is a triple of disjoint exponent sets (A, B, C) of equal size d.
"""
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(m):
    if m < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0:
            return m == q
    dd, s = m - 1, 0
    while dd % 2 == 0:
        dd //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, dd, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def primes_1_mod(N, lo, hi):
    out = []
    q = ((lo - 1) // N) * N + 1
    if q < lo:
        q += N
    while q <= hi:
        if is_prime(q):
            out.append(q)
        q += N
    return out


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def gen_mu(n, p):
    for a in range(2, p):
        x = pow(a, (p - 1) // n, p)
        if pow(x, n // 2, p) != 1:
            return x
    raise ValueError


def mask_to_set(m, n):
    return tuple(i for i in range(n) if m >> i & 1)


# ---------------- dihedral x S3 canonical form ----------------
def dihedral_images(S, n):
    for s in range(n):
        yield tuple(sorted((x + s) % n for x in S))
        yield tuple(sorted((s - x) % n for x in S))


def canon_triple(T, n):
    """Canonical representative of a triple of exponent sets under rotations, reflections and S3."""
    best = None
    for s in range(n):
        for sign in (1, -1):
            img = tuple(sorted(tuple(sorted((sign * x + s) % n for x in S)) for S in T))
            if best is None or img < best:
                best = img
    return best


# ---------------- F_p polynomials ----------------
def locator_p(pts, p):
    poly = [1]
    for x in pts:
        new = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            new[k + 1] = (new[k + 1] + c) % p
            new[k] = (new[k] - x * c) % p
        poly = new
    return poly  # low -> high


def fp_pencil(n, p, g, A, B, C):
    """Return (alpha, beta) with Z_C = alpha Z_A + beta Z_B, or None."""
    d = len(A)
    ZA = locator_p([pow(g, i, p) for i in A], p)
    ZB = locator_p([pow(g, i, p) for i in B], p)
    ZC = locator_p([pow(g, i, p) for i in C], p)
    U = [(ZB[k] - ZA[k]) % p for k in range(d + 1)]
    V = [(ZC[k] - ZA[k]) % p for k in range(d + 1)]
    ts = [k for k in range(d) if U[k]]
    if not ts:
        return None
    t = max(ts)
    beta = V[t] * pow(U[t], p - 2, p) % p
    alpha = (1 - beta) % p
    if all((ZC[k] - alpha * ZA[k] - beta * ZB[k]) % p == 0 for k in range(d + 1)):
        return alpha, beta
    return None


# ---------------- Z[zeta_n] arithmetic (mod x^{n/2}+1) ----------------
def cyc_mul(a, b, h):
    r = [0] * h
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j
                    if k < h:
                        r[k] += x * y
                    else:
                        r[k - h] -= x * y
    return r


def cyc_root(e, n):
    h = n // 2
    e %= n
    v = [0] * h
    if e < h:
        v[e] = 1
    else:
        v[e - h] = -1
    return v


def locator_char0(S, n):
    h = n // 2
    one = [1] + [0] * (h - 1)
    poly = [one]
    for s in S:
        z = cyc_root(s, n)
        new = [[0] * h for _ in range(len(poly) + 1)]
        for k, c in enumerate(poly):
            new[k + 1] = [x + y for x, y in zip(new[k + 1], c)]
            zc = cyc_mul(z, c, h)
            new[k] = [x - y for x, y in zip(new[k], zc)]
        poly = new
    return poly


def char0_pencil(A, B, C, n):
    h = n // 2
    ZA, ZB, ZC = (locator_char0(S, n) for S in (A, B, C))
    d = len(A)
    U = [[x - y for x, y in zip(ZB[k], ZA[k])] for k in range(d)]
    V = [[x - y for x, y in zip(ZC[k], ZA[k])] for k in range(d)]
    t = max(k for k in range(d) if any(U[k]))
    for k in range(d):
        if cyc_mul(V[t], U[k], h) != cyc_mul(U[t], V[k], h):
            return False
    return True


# ---------------- census driver ----------------
def run_penum(n, d, p, threads=3, exe=None, cache_dir=None):
    """Run penum and return (g, list of canonical classes)."""
    exe = exe or os.environ.get("PENUM", os.path.join(HERE, "penum"))
    out = None
    cache = None
    if cache_dir:
        cache = os.path.join(cache_dir, "raw_%d_%d_%d.txt" % (n, d, p))
        if os.path.exists(cache):
            out = open(cache).read()
    if out is None:
        out = subprocess.run(["nice", "-n", "10", exe, str(n), str(d), str(p), str(threads)],
                             capture_output=True, text=True, check=True).stdout
        if cache:
            with open(cache, "w") as f:
                f.write(out)
    lines = out.strip().split("\n")
    g = int(lines[0].split("g=")[1].split()[0])
    assert lines[-1].startswith("# done"), "incomplete run"
    classes = set()
    for ln in lines[1:]:
        if ln.startswith("#") or not ln.strip():
            continue
        if any(not x or any(ch not in "0123456789abcdefABCDEF" for ch in x) for x in ln.split()):
            raise ValueError(f"malformed census line: {ln!r}")
        a, b, c = (int(x, 16) for x in ln.split())
        T = (mask_to_set(a, n), mask_to_set(b, n), mask_to_set(c, n))
        classes.add(canon_triple(T, n))
    return g, sorted(classes)


# ---------------- invariants ----------------
def antipodal(S, n):
    Ss = set(S)
    return all((x + n // 2) % n in Ss for x in S)


def parity_counts(S):
    e = sum(1 for x in S if x % 2 == 0)
    return e, len(S) - e


def antipodal_on_class(S, n, eps):
    Ss = set(S)
    return all((x + n // 2) % n in Ss for x in S if x % 2 == eps)


def pl_violation(T, n):
    """Largest k such that some fibre S has k points in a parity class eps while the other two fibres
    are not both antipodally symmetric on the class 1-eps (k = 0 if never).  For the conditional
    reduction PL(m)/PL*(k), also return the largest min(e,o) over fibres S whose two partners are not
    both globally antipodal."""
    best_one = 0
    best_two = 0
    for i in range(3):
        S = T[i]
        others = [T[j] for j in range(3) if j != i]
        e, o = parity_counts(S)
        for eps, cnt in ((0, e), (1, o)):
            if not all(antipodal_on_class(X, n, 1 - eps) for X in others):
                best_one = max(best_one, cnt)
        if not all(antipodal(X, n) for X in others):
            best_two = max(best_two, min(e, o))
    return best_one, best_two


def ramification(n, p, g, A, B, C):
    """(e_0, e_inf) of phi = Z_A/Z_B for an F_p pencil."""
    d = len(A)
    ZA = locator_p([pow(g, i, p) for i in A], p)
    ZB = locator_p([pow(g, i, p) for i in B], p)
    G = [(x - y) % p for x, y in zip(ZA, ZB)]
    einf = d - max(k for k in range(d + 1) if G[k])
    # at 0: phi - phi(0) vanishes to order e_0: Z_A - c Z_B with c = Z_A(0)/Z_B(0)
    c = ZA[0] * pow(ZB[0], p - 2, p) % p
    H = [(x - c * y) % p for x, y in zip(ZA, ZB)]
    e0 = min(k for k in range(d + 1) if H[k])
    return e0, einf
