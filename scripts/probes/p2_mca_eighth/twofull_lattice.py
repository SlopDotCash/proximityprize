r"""Exact characteristic-zero census of TWO-FULL-FIBRE configurations on mu_n (n = 2^nu) by
cyclotomic-unit linearisation.

Setting.  A1, A2 disjoint subsets of Z/n with |A1| = |A2| = m (full fibres of f = Z_A1/(c Z_A2)),
h = 1_A1 - 1_A2.  For a grid point zeta^j outside A1 u A2,
    R(zeta^j) = prod_a (zeta^j - zeta^a)^{h(a)} = prod_a (1 - zeta^{a-j})^{h(a)}      (sum h = 0).
Distribution:  for k = 2^s r (r odd),  1 - zeta^k = prod_{u : 2^s u = k mod n} (1 - zeta^u),
all u odd.  Sign:  1 - zeta^{-u} = -zeta^{-u} (1 - zeta^u).  Hence
    R(zeta^j) = zeta^{w_j} * prod_{ubar} (1 - zeta^ubar)^{e_j(ubar)},
ubar over canonical odd residues mod sign (n/4 of them), with
    e_j = sum_a h(a) M(a - j),   w_j = sum_a h(a) rho(a - j)  (mod n).
THEOREM (in-tree parity lemma input; Cramer-Ducas-Peikert-Regev Sec. 3; nonvanishing of L(1,chi)):
the n/4 numbers 1 - zeta^ubar are multiplicatively independent modulo roots of unity.
Therefore  R(zeta^j) = R(zeta^j')  <=>  e_j = e_j'  and  w_j = w_j' (mod n).
So the third fibre of the two-full map is a class of the integer data (e_j, w_j): an exact,
field-free criterion.

Search.  Any configuration with |A3| >= t0 contains a test set T (|T| = t0) with 0 in T
(rotation).  For T the admissible h form the rational kernel K_T of the integer matrix
    rows (j in T\{j0}, ubar):  M(a - j)[ubar] - M(a - j0)[ubar],   columns a not in T.
DFS over T = {0 < j1 < j2 < ...}; prune when dim K_T = 0 (rank computed modulo a prime
p > max: rank mod p <= rank over Q, so a zero kernel mod p is a zero kernel over Q).
At the leaves (|T| = tmax) enumerate all h in K_T with entries in {0, +-1}, sum 0, nonzero,
via the reduced echelon form (3^d choices of the free coordinates, d = dim K_T), then compute
the full third fibre.  Every configuration with |A3| >= tmax is found.

usage: python3 twofull_lattice.py n tmax [maxdim]
"""
import sys, itertools, json, time
from fractions import Fraction
import numpy as np

PR = 2147483647  # prime for rank pruning


def setup(n):
    canon = sorted(set(min(u, n - u) for u in range(1, n, 2)))
    idx = {u: i for i, u in enumerate(canon)}
    D = n // 4
    M = np.zeros((n, D), dtype=np.int64)
    rho = np.zeros(n, dtype=np.int64)
    for k in range(1, n):
        s = (k & -k).bit_length() - 1
        sols = [u for u in range(n) if (u << s) % n == k]
        assert len(sols) == 1 << s and all(u % 2 == 1 for u in sols)
        for u in sols:
            ub = min(u, n - u)
            M[k, idx[ub]] += 1
            if u != ub:
                rho[k] = (rho[k] + n // 2 - ub) % n
    return canon, M, rho


def edata(n, M, rho, h):
    """e_j (rows) and w_j for all j, given h (array length n)"""
    supp = np.nonzero(h)[0]
    E = np.zeros((n, M.shape[1]), dtype=np.int64)
    W = np.zeros(n, dtype=np.int64)
    for j in range(n):
        if h[j] != 0:
            continue
        for a in supp:
            E[j] += h[a] * M[(a - j) % n]
            W[j] += h[a] * rho[(a - j) % n]
        W[j] %= n
    return E, W


def rank_mod_p(A):
    A = A.copy() % PR
    r, c = A.shape
    rk = 0
    for col in range(c):
        piv = None
        for i in range(rk, r):
            if A[i, col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[[rk, piv]] = A[[piv, rk]]
        inv = pow(int(A[rk, col]), PR - 2, PR)
        A[rk] = (A[rk] * inv) % PR
        col_vals = A[:, col].copy()
        col_vals[rk] = 0
        nz = np.nonzero(col_vals)[0]
        if len(nz):
            A[nz] = (A[nz] - np.outer(col_vals[nz], A[rk]) % PR) % PR
        rk += 1
        if rk == r:
            break
    return rk


def test_matrix(n, M, T, cols):
    j0 = T[0]
    rows = []
    for j in T[1:]:
        blk = np.array([M[(a - j) % n] - M[(a - j0) % n] for a in cols]).T  # D x len(cols)
        rows.append(blk)
    # sum h = 0  (|A1| = |A2| for two full fibres of a degree-m map)
    rows.append(np.ones((1, len(cols)), dtype=np.int64))
    return np.vstack(rows)


def rref_kernel_Q(A):
    """exact rational kernel basis of integer matrix A (list of lists); returns (free, basis)"""
    rows = [[Fraction(int(x)) for x in r] for r in A]
    ncol = len(rows[0]) if rows else 0
    piv_cols = []
    rk = 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][c]
        rows[rk] = [x / pv for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        piv_cols.append(c)
        rk += 1
    free = [c for c in range(ncol) if c not in piv_cols]
    basis = []
    for fc in free:
        v = [Fraction(0)] * ncol
        v[fc] = Fraction(1)
        for i, pc in enumerate(piv_cols):
            v[pc] = -rows[i][fc]
        basis.append(v)
    return free, basis, piv_cols, rows[:rk]


def ternary_in_kernel(free, piv_cols, R, ncol, maxdim):
    """all vectors with entries in {0,+-1} in the kernel (given RREF rows R), sum = 0, nonzero"""
    d = len(free)
    if d == 0:
        return []
    if d > maxdim:
        raise RuntimeError(f"kernel dim {d} > maxdim")
    out = []
    # pivot value = - sum_f R[i][f] * x_f
    coef = [[-R[i][f] for f in free] for i in range(len(piv_cols))]
    for xs in itertools.product((0, 1, -1), repeat=d):
        if not any(xs):
            continue
        ok = True
        vals = {}
        for i, pc in enumerate(piv_cols):
            v = sum(c * x for c, x in zip(coef[i], xs) if x)
            if v not in (0, 1, -1):
                ok = False
                break
            vals[pc] = int(v)
        if not ok:
            continue
        vec = [0] * ncol
        for f, x in zip(free, xs):
            vec[f] = x
        for pc, v in vals.items():
            vec[pc] = v
        if sum(vec) != 0:
            continue
        out.append(vec)
    return out


def census(n, tmax, maxdim=16, verbose=True):
    canon, M, rho = setup(n)
    found = {}
    t0 = time.time()
    nodes = 0
    leaves = 0
    maxd_seen = 0

    def dfs(T):
        nonlocal nodes, leaves, maxd_seen
        nodes += 1
        cols = [a for a in range(n) if a not in T]
        A = test_matrix(n, M, T, cols)
        if A.shape[0] > 0:
            rk = rank_mod_p(A)
            dim = len(cols) - rk
        else:
            dim = len(cols)
        if dim == 0:
            return
        if len(T) == tmax:
            leaves += 1
            free, basis, piv_cols, R = rref_kernel_Q(A.tolist())
            maxd_seen = max(maxd_seen, len(free))
            for vec in ternary_in_kernel(free, piv_cols, R, len(cols), maxdim):
                h = np.zeros(n, dtype=np.int64)
                for a, x in zip(cols, vec):
                    h[a] = x
                E, W = edata(n, M, rho, h)
                j0 = T[0]
                if any(W[j] != W[j0] for j in T):
                    continue
                A3 = [j for j in range(n) if h[j] == 0 and np.array_equal(E[j], E[j0]) and W[j] == W[j0]]
                A1 = [a for a in range(n) if h[a] == 1]
                A2 = [a for a in range(n) if h[a] == -1]
                key = canon_config(A1, A2, A3, n)
                if key not in found:
                    found[key] = (len(A1), len(A3))
            return
        for j in range(T[-1] + 1, n):
            dfs(T + [j])

    dfs([0])
    if verbose:
        print(f"n={n} tmax={tmax}: nodes {nodes}, leaves {leaves}, max kernel dim at leaves {maxd_seen}, "
              f"configurations {len(found)}, time {time.time()-t0:.1f}s", flush=True)
    return found


def canon_config(S1, S2, S3, n):
    best = None
    fib = [tuple(S1), tuple(S2), tuple(S3)]
    for t in range(1, n, 2):
        for b in range(n):
            imgs = [tuple(sorted((t * i + b) % n for i in F)) for F in fib]
            key = tuple(sorted(imgs, key=lambda s: (-len(s), s)))
            if best is None or key < best:
                best = key
    return best


if __name__ == "__main__":
    if not 3 <= len(sys.argv) <= 4:
        sys.exit("usage: twofull_lattice.py n tmax [maxdim]")
    try:
        n = int(sys.argv[1])
        tmax = int(sys.argv[2])
        maxdim = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    except ValueError:
        sys.exit("usage: twofull_lattice.py n tmax [maxdim]")
    if n < 8 or n & (n - 1) or tmax < 1 or maxdim < 0:
        sys.exit("usage: twofull_lattice.py n tmax [maxdim]")
    found = census(n, tmax, maxdim)
    bym = {}
    for key, (m, c) in found.items():
        bym.setdefault(m, []).append((c, key))
    res = {}
    for m in sorted(bym):
        lst = sorted(bym[m], key=lambda z: -z[0])
        cs = sorted(set(c for c, _ in lst), reverse=True)
        print(f"  m={m}: third-fibre sizes {cs}, max r = {2*m + lst[0][0]}, score {4*m + 2*lst[0][0] - 3*m}, "
              f"#classes {len(lst)}; extremal: {[list(map(list, k)) for c, k in lst if c == lst[0][0]][:4]}")
        res[m] = [[c, [list(s) for s in k]] for c, k in lst]
    with open(f"twofull_n{n}_t{tmax}.json", "w") as f:
        json.dump(res, f)
