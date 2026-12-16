
import sys as _sys

if len(_sys.argv) < 7 or (__name__ == "__main__" and len(_sys.argv) > 7):
    _sys.exit("usage: brute_gf.py P M N K E MODE")
try:
    _p, _m, _n, _k, _e = (int(_sys.argv[i]) for i in range(1, 6))
    if (_p, _m) not in {(2, 4), (3, 2), (5, 2), (2, 3), (7, 2)} or _n - _k != 4:
        raise ValueError
    if _sys.argv[6] != "smooth":
        int(_sys.argv[6])
except ValueError:
    _sys.exit("usage: brute_gf.py P M N K E MODE")

# Same exhaustive count as brute_secant.py but over GF(p^m) via tables (char 2, 3, 5 tests).
import itertools, sys, random
p = int(sys.argv[1]); m = int(sys.argv[2]); n, k, e = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
mode = sys.argv[6]
N = n - k; assert N == 4
q = p**m
# irreducible polynomials (monic, coefficients low->high) for small cases
IRR = {(2,4): [1,1,0,0,1], (3,2): [2,2,1], (5,2): [2,1,1], (2,3): [1,1,0,1], (7,2): [3,1,1]}
poly = IRR[(p,m)]
def to_vec(a): return [(a // p**i) % p for i in range(m)]
def to_int(v): return sum(c * p**i for i, c in enumerate(v))
ADD = [[to_int([(x+y) % p for x, y in zip(to_vec(a), to_vec(b))]) for b in range(q)] for a in range(q)]
def mulv(u, v):
    r = [0]*(2*m-1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            r[i+j] = (r[i+j] + x*y) % p
    for d in range(2*m-2, m-1, -1):
        c = r[d]
        if c:
            for i in range(m+1):
                r[d-m+i] = (r[d-m+i] - c*poly[i]) % p
    return r[:m]
MUL = [[to_int(mulv(to_vec(a), to_vec(b))) for b in range(q)] for a in range(q)]
NEG = [next(b for b in range(q) if ADD[a][b] == 0) for a in range(q)]
INV = [None] + [next(b for b in range(1, q) if MUL[a][b] == 1) for a in range(1, q)]
def sub(a, b): return ADD[a][NEG[b]]
def pw(a, t):
    r = 1
    for _ in range(t): r = MUL[r][a]
    return r
# check field: every nonzero has inverse
assert all(INV[a] is not None for a in range(1, q))
if mode == 'smooth':
    assert (q - 1) % n == 0
    gen = next(x for x in range(2, q) if pw(x, n) == 1 and pw(x, n//2) != 1)
    dom = [pw(gen, i) for i in range(n)]
else:
    random.seed(int(mode)); dom = random.sample(range(q), n)
cols = []
for i, x in enumerate(dom):
    v = 1
    for j, y in enumerate(dom):
        if j != i: v = MUL[v][sub(x, y)]
    v = INV[v]
    cols.append(tuple(MUL[v][pw(x, t)] for t in range(N)))
def normalize(P):
    for c in P:
        if c:
            ic = INV[c]; return tuple(MUL[x][ic] for x in P)
    return None
def lin(coeffs, vecs):
    out = [0]*N
    for c, v in zip(coeffs, vecs):
        for t in range(N): out[t] = ADD[out[t]][MUL[c][v[t]]]
    return tuple(out)
mask = {}
for si, T in enumerate(itertools.combinations(range(n), e)):
    vecs = [cols[t] for t in T]
    for coeffs in itertools.product(range(q), repeat=e):
        if not any(coeffs): continue
        P = normalize(lin(coeffs, vecs))
        mask[P] = mask.get(P, 0) | (1 << si)
best = 0; info = None; nlines = 0
for c1, c2 in itertools.combinations(range(N), 2):
    free1 = [c for c in range(c1+1, N) if c != c2]; free2 = [c for c in range(c2+1, N)]
    for a in itertools.product(range(q), repeat=len(free1)):
        r1 = [0]*N; r1[c1] = 1
        for c, x in zip(free1, a): r1[c] = x
        for b in itertools.product(range(q), repeat=len(free2)):
            r2 = [0]*N; r2[c2] = 1
            for c, x in zip(free2, b): r2[c] = x
            nlines += 1
            pts = [tuple(r1)] + [normalize(tuple(ADD[y][MUL[z][x]] for x, y in zip(r1, r2))) for z in range(q)]
            ms = [mask.get(P, 0) for P in pts]
            if sum(1 for mm in ms if mm) <= best: continue
            for Qi, mQ in enumerate(ms):
                c = sum(1 for Pi, mm in enumerate(ms) if Pi != Qi and (mm & ~mQ))
                if c > best: best = c; info = (tuple(r1), tuple(r2), Qi)
print(f"GF({p}^{m}) n={n} k={k} e={e} mode={mode} dom={dom} lines={nlines} maxbad={best} (Lean cap 3(h+1)={3*(n//4+1)})")
