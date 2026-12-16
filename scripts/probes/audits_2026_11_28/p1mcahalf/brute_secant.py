# Exhaustive max MCA bad-scalar count M(e) for RS[F_q, dom, k] with N = n-k = 4 (P^3), via
# syndromes: z bad for (u0,u1) iff sigma0 + z sigma1 in <h_T>, |T| <= e, sigma1 notin <h_T>.
# Projectively: over all lines l in P^3 and all "infinity" points Q on l,
#   M = max #{P in l, P != Q : P lies on some e-secant span not containing Q}
# (plus the degenerate case sigma0 in span(sigma1), which gives at most 1).
import itertools, sys, random
# Refuse impossible parameters instead of reporting a maxbad for a
# search that never ran: e > n has no e-subsets (maxbad=0), a composite
# q has no F_q inverses for pow(a, q-2, q), a bogus mode tracebacked in
# int(mode), and extra arguments were silently dropped.
if len(sys.argv) not in (5, 6):
    sys.exit("usage: brute_secant.py q n k e [smooth|seed]")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:5]):
    sys.exit("usage: brute_secant.py q n k e [smooth|seed]")
try:
    q, n, k, e = map(int, sys.argv[1:5])
except ValueError:
    sys.exit(f"q, n, k and e must be integers, got {sys.argv[1:5]!r}")
mode = sys.argv[5] if len(sys.argv) > 5 else 'smooth'
def is_prime(v):
    if v < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if v % p == 0:
            return v == p
    d, r = v - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % v == 0:
            continue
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
if q >= 2**64 or not is_prime(q):
    sys.exit(f"q must be prime and below 2^64 for the F_q arithmetic, got {q}")
if k < 0 or n - k != 4:
    sys.exit(f"need k >= 0 and n - k = 4 (lines of P^3 only), got n={n} k={k}")
if not 0 <= e <= n:
    sys.exit(f"need 0 <= e <= n, got e={e} n={n}")
N = n - k
def inv(a): return pow(a, q-2, q)
if mode == 'smooth':
    if (q - 1) % n != 0:
        sys.exit(f"smooth domain needs n | q-1, got n={n} q={q}")
    factors, rest, p = [], n, 2
    while p * p <= rest:
        if rest % p == 0:
            factors.append(p)
            while rest % p == 0:
                rest //= p
        p += 1
    if rest > 1:
        factors.append(rest)
    gen = next((x for x in range(2, q)
                if pow(x, n, q) == 1 and all(pow(x, n // f, q) != 1 for f in factors)), None)
    if gen is None:
        sys.exit(f"no element of order {n} in F_{q}")
    dom = [pow(gen, i, q) for i in range(n)]
else:
    try:
        seed = int(mode)
    except ValueError:
        sys.exit(f"mode must be 'smooth' or an integer seed, got {mode!r}")
    if n > q:
        sys.exit(f"seed domain needs n <= q distinct points, got n={n} q={q}")
    random.seed(seed); dom = random.sample(range(q), n)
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
# span points of each e-subset T (as set of normalized projective points)
mask = {}
subsets = list(itertools.combinations(range(n), e))
for si, T in enumerate(subsets):
    vecs = [cols[t] for t in T]
    for coeffs in itertools.product(range(q), repeat=e):
        if not any(coeffs): continue
        p = normalize(tuple(sum(c*v[t] for c, v in zip(coeffs, vecs)) % q for t in range(N)))
        mask[p] = mask.get(p, 0) | (1 << si)
best = 0; bestinfo = None; nlines = 0
# enumerate 2-dim subspaces of F_q^4 by RREF
for c1, c2 in itertools.combinations(range(N), 2):
    free1 = [c for c in range(c1+1, N) if c != c2]
    free2 = [c for c in range(c2+1, N)]
    for a in itertools.product(range(q), repeat=len(free1)):
        r1 = [0]*N; r1[c1] = 1
        for c, x in zip(free1, a): r1[c] = x
        for b in itertools.product(range(q), repeat=len(free2)):
            r2 = [0]*N; r2[c2] = 1
            for c, x in zip(free2, b): r2[c] = x
            nlines += 1
            pts = [tuple(r2)] + [normalize(tuple((x + z*y) % q for x, y in zip(r2, r1))) for z in range(q)]
            pts[0] = normalize(tuple(r1))  # point r1 itself
            pts = [tuple(r1)] + [normalize(tuple((y + z*x) % q for x, y in zip(r1, r2))) for z in range(q)]
            ms = [mask.get(P, 0) for P in pts]
            if sum(1 for m in ms if m) <= best: continue
            for Qi, mQ in enumerate(ms):
                c = sum(1 for Pi, m in enumerate(ms) if Pi != Qi and (m & ~mQ))
                if c > best:
                    best = c; bestinfo = (tuple(r1), tuple(r2), Qi)
print(f"q={q} n={n} k={k} e={e} mode={mode} dom={dom} lines={nlines} maxbad={best} info={bestinfo}")
