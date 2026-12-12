r"""Verify candidate saturated quartets found by quartet_search.py.

For a candidate (n, D, classes E_ij) compute, over F_p (p = 2013265921, a primitive n-th root of
unity g), a basis of the solution space V of the one-coordinate system, form the quartet
W_i = (f_i^(1), f_i^(2)) from two basis vectors (W_0 = 0), and report:
  * the degrees of the six head differences,
  * whether the four triangle determinants are nonzero (no collinear triple),
  * the coincidence sets actually realised on mu_n (all pairs, all sites),
  * the meeting excess Q = sum_x (largest block - 1) and whether Q = 4D.
A candidate with a zero triangle determinant is degenerate (it is a collinear triple plus a
fourth head, or has two equal heads) and is not a planar quartet.

usage: python3 quartet_verify.py quartets_n{n}_D{D}_{pattern}.json
"""
import sys, json, itertools
from quartet_search import P, prim_root_of_unity


def nullspace(rows, ncols):
    A = [r[:] for r in rows]
    piv = []
    rk = 0
    for c in range(ncols):
        pr = None
        for i in range(rk, len(A)):
            if A[i][c] % P:
                pr = i
                break
        if pr is None:
            continue
        A[rk], A[pr] = A[pr], A[rk]
        inv = pow(A[rk][c], P - 2, P)
        A[rk] = [(x * inv) % P for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % P:
                f = A[i][c]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[rk])]
        piv.append(c)
        rk += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-A[i][fc]) % P
        basis.append(v)
    return basis


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % P
    return r


def polysub(a, b):
    L = max(len(a), len(b))
    a = a + [0] * (L - len(a))
    b = b + [0] * (L - len(b))
    return [(x - y) % P for x, y in zip(a, b)]


def deg(a):
    for i in range(len(a) - 1, -1, -1):
        if a[i] % P:
            return i
    return -1


def ev(a, x):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % P
    return r


def system(n, D, g, E):
    pw = [[pow(g, (x * i) % n, P) for i in range(D + 1)] for x in range(n)]
    z = [0] * (D + 1)
    rows = []
    for key, S in E.items():
        i, j = int(key[0]), int(key[1])
        for x in S:
            v = pw[x]
            neg = [(-a) % P for a in v]
            blocks = {1: z, 2: z, 3: z}
            if i == 0:
                blocks[j] = v
            else:
                blocks[i] = v
                blocks[j] = neg
            rows.append(blocks[1] + blocks[2] + blocks[3])
    return rows


def analyse(n, D, E, seed=1):
    """two coordinates = two random combinations of the whole solution basis"""
    import random
    rnd = random.Random(seed)
    g = prim_root_of_unity(n)
    rows = system(n, D, g, E)
    B = nullspace(rows, 3 * (D + 1))
    if len(B) < 2:
        return {"nullity": len(B)}
    if len(B) == 2:
        c1, c2 = [1, 0], [0, 1]
    else:
        c1 = [rnd.randrange(P) for _ in B]
        c2 = [rnd.randrange(P) for _ in B]
    v1 = [sum(c * b[k] for c, b in zip(c1, B)) % P for k in range(3 * (D + 1))]
    v2 = [sum(c * b[k] for c, b in zip(c2, B)) % P for k in range(3 * (D + 1))]
    W = [([0], [0])]
    for i in range(3):
        W.append((v1[i * (D + 1):(i + 1) * (D + 1)], v2[i * (D + 1):(i + 1) * (D + 1)]))

    def det3(p, q, r):
        x1 = polysub(q[0], p[0]); y1 = polysub(q[1], p[1])
        x2 = polysub(r[0], p[0]); y2 = polysub(r[1], p[1])
        return polysub(polymul(x1, y2), polymul(x2, y1))

    tri = {}
    for T in itertools.combinations(range(4), 3):
        tri[T] = deg(det3(W[T[0]], W[T[1]], W[T[2]]))
    diffdeg = {}
    for i, j in itertools.combinations(range(4), 2):
        diffdeg[f"{i}{j}"] = max(deg(polysub(W[j][0], W[i][0])), deg(polysub(W[j][1], W[i][1])))
    Q = 0
    real = {}
    for x in range(n):
        X = pow(g, x, P)
        vals = [(ev(w[0], X), ev(w[1], X)) for w in W]
        best = max(vals.count(v) for v in vals)
        Q += best - 1
        for i, j in itertools.combinations(range(4), 2):
            if vals[i] == vals[j]:
                real.setdefault(f"{i}{j}", []).append(x)
    return {"nullity": len(B), "triangle_degrees": {str(k): v for k, v in tri.items()},
            "difference_degrees": diffdeg, "excess": Q, "saturated": Q == 4 * D, "realised": real}


def load_quartets(path):
    """Check the full quartet_search format before printing any results."""
    try:
        with open(path, encoding="utf-8") as handle:
            d = json.load(handle)
    except (OSError, ValueError) as error:
        sys.exit(f"cannot read quartet JSON {path}: {error}")
    if not isinstance(d, dict) or not all(
            type(d.get(key)) is int for key in ("n", "D")) or not isinstance(d.get("hits"), list):
        sys.exit("quartet JSON must have integer n, D and a hits list")
    n, D = d["n"], d["D"]
    if not 0 < 4 * D <= n or (P - 1) % n:
        sys.exit("quartets require 0 < 4D <= n and n dividing p-1")
    if not d["hits"]:
        sys.exit(f"{path}: no quartet hits to verify")
    for hit in d["hits"]:
        E = hit.get("E") if isinstance(hit, dict) else None
        if not isinstance(E, dict) or set(E) != {"01", "02", "03", "12", "13", "23"}:
            sys.exit("each hit must give all six agreement classes")
        if any(not isinstance(sites, list) or len(sites) > D for sites in E.values()):
            sys.exit("each agreement class must be a list of at most D sites")
        sites = [x for group in E.values() for x in group]
        if (any(type(x) is not int or not 0 <= x < n for x in sites)
                or len(sites) != 4 * D or len(set(sites)) != 4 * D
                or any(len(E[a]) != len(E[b]) for a, b in
                       (("01", "23"), ("02", "13"), ("03", "12")))):
            sys.exit("expected 4D distinct in-range sites and equal sizes for opposite classes")
    return d


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: quartet_verify.py QUARTETS.json")
    d = load_quartets(sys.argv[1])
    n, D = d["n"], d["D"]
    for h in d["hits"]:
        r = analyse(n, D, h["E"])
        print(json.dumps(r))
