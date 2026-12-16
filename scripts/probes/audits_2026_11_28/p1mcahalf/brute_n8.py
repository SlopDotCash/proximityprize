# Brute-force max MCA bad-scalar count at n=8, k=4, e=2 (h=2): Lean family_card claims <= 3(h+1)=9
# on every injective domain over every field. Uses the syndrome/secant formulation:
# z bad for (u0,u1) iff sigma0+z*sigma1 in <h_T> for some |T|=e with sigma1 notin <h_T>.
import itertools, sys, random


def _is_prime(m):
    if m < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if m % p == 0:
            return m == p
    d, r = m - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in small:
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(r - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def line_points(direction, origin, q, normalize):
    """The direction at infinity and q affine points on the projective line."""
    return [normalize(tuple(direction))] + [
        normalize(tuple((a + z * b) % q for a, b in zip(origin, direction)))
        for z in range(q)
    ]


def main():
    # The arithmetic below is field arithmetic mod q: a composite q has no
    # inverses for pow(a, q-2, q) to return, and 'smooth' needs an element
    # of order 8, i.e. 8 | q-1. Both used to crash (StopIteration / a
    # zero inverse) or, worse, enumerate over a ring. Extra arguments
    # were silently dropped.
    if not 2 <= len(sys.argv) <= 3:
        sys.exit("usage: brute_n8.py q [smooth|SEED]")
    if not (sys.argv[1].isascii() and sys.argv[1].isdigit()):
        sys.exit("usage: brute_n8.py q [smooth|SEED]")
    try:
        q = int(sys.argv[1])
    except ValueError:
        sys.exit(f"q must be an integer, got {sys.argv[1]!r}")
    mode = sys.argv[2] if len(sys.argv) > 2 else 'smooth'
    if q > sys.maxsize:
        # Both random.sample(range(q), n) and itertools.product need this length.
        sys.exit(f"q exceeds the platform range limit {sys.maxsize}")
    if not _is_prime(q):
        sys.exit(f"q must be prime, got {q}")
    if mode == 'smooth':
        if q % 8 != 1:
            sys.exit(f"smooth mode needs 8 | q-1 for an order-8 domain, got q={q}")
    else:
        try:
            int(mode)
        except ValueError:
            sys.exit(f"mode must be 'smooth' or an integer seed, got {mode!r}")
        if q < 8:
            sys.exit(f"a random domain of 8 distinct points needs q >= 8, got q={q}")
    n, k, e = 8, 4, 2
    N = n - k
    def inv(a): return pow(a, q-2, q)
    # domain
    if mode == 'smooth':
        gen = next(x for x in range(2, q) if pow(x, n, q) == 1 and all(pow(x, d, q) != 1 for d in (1,2,4)))
        dom = [pow(gen, i, q) for i in range(n)]
    else:
        random.seed(int(mode)); dom = random.sample(range(q), n)
    # parity check columns: v_i * (1, x_i, ..., x_i^{N-1}), v_i = 1/prod_{j!=i}(x_i-x_j)
    cols = []
    for i, x in enumerate(dom):
        v = 1
        for j, y in enumerate(dom):
            if j != i: v = v * (x - y) % q
        v = inv(v)
        cols.append(tuple(v * pow(x, t, q) % q for t in range(N)))
    def normalize(p):
        for c in p:
            if c % q:
                ic = inv(c); return tuple(x * ic % q for x in p)
        return None
    # projective points of P^{N-1}
    def rank(vecs):
        m = [list(v) for v in vecs]; r = 0; ncol = N
        for c in range(ncol):
            piv = next((i for i in range(r, len(m)) if m[i][c] % q), None)
            if piv is None: continue
            m[r], m[piv] = m[piv], m[r]
            ip = inv(m[r][c]); m[r] = [x * ip % q for x in m[r]]
            for i in range(len(m)):
                if i != r and m[i][c] % q:
                    f = m[i][c]; m[i] = [(a - f*b) % q for a, b in zip(m[i], m[r])]
            r += 1
        return r
    secants = [ (cols[a], cols[b]) for a, b in itertools.combinations(range(n), 2) ]
    def on_secant(P, s):
        return rank([s[0], s[1], P]) == 2
    # enumerate lines via pairs of points in reduced echelon form: iterate over 2-dim subspaces
    pts = []
    for v in itertools.product(range(q), repeat=N):
        p = normalize(v)
        if p == v: pts.append(v)
    best = 0; bestinfo = None
    seen = set()
    cnt = 0
    for i, A in enumerate(pts):
        for B in pts[i+1:]:
            # canonical key: RREF of the 2x4 matrix
            m = [list(A), list(B)]
            # compute rref
            r = 0; piv = []
            for c in range(N):
                pr = next((t for t in range(r, 2) if m[t][c] % q), None)
                if pr is None: continue
                m[r], m[pr] = m[pr], m[r]
                ip = inv(m[r][c]); m[r] = [x*ip % q for x in m[r]]
                for t in range(2):
                    if t != r and m[t][c] % q:
                        f = m[t][c]; m[t] = [(a - f*b) % q for a, b in zip(m[t], m[r])]
                r += 1; piv.append(c)
            key = (tuple(m[0]), tuple(m[1]))
            if key in seen: continue
            seen.add(key)
            cnt += 1
            L0, L1 = m[0], m[1]
            linepts = line_points(L0, L1, q, normalize)
            # for each secant: points of the line on it
            cover = []  # list of (secant index, set of line point indices)
            for si, s in enumerate(secants):
                on = [pi for pi, P in enumerate(linepts) if on_secant(P, s)]
                if on: cover.append(set(on))
            if not cover: continue
            # choose infinity point Q (index), count covered P != Q by secants not containing Q
            for Q in range(q+1):
                covered = set()
                for c in cover:
                    if Q in c: continue
                    covered |= c
                covered.discard(Q)
                if len(covered) > best:
                    best = len(covered); bestinfo = (key, Q)
    print("q", q, "mode", mode, "domain", dom, "lines", cnt, "max bad", best, "bound 3(h+1) =", 9, bestinfo)



if __name__ == "__main__":
    main()
