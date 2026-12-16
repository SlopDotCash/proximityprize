#!/usr/bin/env python3
"""Census search on mu_n (n = 16) for one cell (k, r): structured seeds + hill climbing.
Usage: inv_census_run.py n k r restarts seed
Writes inv_census_n{n}_k{k}_r{r}.jsonl with the best configurations found (list size, apolar type,
agreement sets).  Lower bounds only (a search, not a proof); the exact upper-bound side is separate.
"""
import sys, json, random, time
from itertools import combinations
from collections import Counter, defaultdict
from inv_census_lib import Census

def rational_centres(C, r, top=3):
    """best rational-type centres: classes of t-subsets S by bottom a / top b coefficients, a+b=r+1"""
    n, k, P = C.n, C.k, C.p
    t = k + r
    out = []
    locs = {}
    for S in combinations(range(n), t):
        poly = [1]
        for j in S:
            rt = C.pts[j]
            new = [0] * (len(poly) + 1)
            for i, c in enumerate(poly):
                new[i + 1] = (new[i + 1] + c) % P
                new[i] = (new[i] - rt * c) % P
            poly = new
        locs[S] = poly
    for a in range(0, r + 2):
        b = r + 1 - a
        cnt = Counter()
        rep = {}
        for S, Z in locs.items():
            key = (tuple(Z[:a]), tuple(Z[t - b + 1:t]))
            cnt[key] += 1
            rep.setdefault(key, S)
        for key, m in cnt.most_common(top):
            S0 = rep[key]
            Z = locs[S0]
            W = [0] * (t + 1)
            for i in range(a):
                W[i] = Z[i]
            for i in range(t - b + 1, t + 1):
                W[i] = Z[i]
            w = []
            for x in C.pts:
                val = 0
                for c in reversed(W):
                    val = (val * x + c) % P
                w.append(val * pow(pow(x, a, P), P - 2, P) % P)
            out.append((f"rational(a={a},b={b})", w))
    return out

def product_centre(C, c):
    P = C.p
    return [(pow(x, C.k, P) + c * pow(x, P - 2, P)) % P for x in C.pts]

def describe(C, w, r):
    t = C.k + r
    Vu, agree = C.list_profile(w)
    cnt = agree.sum(axis=1)
    mem = [tuple(int(i) for i in agree[s].nonzero()[0]) for s in range(len(Vu)) if cnt[s] >= t]
    ap = C.apolar(w, r)
    return len(mem), mem, ap

def main():
    if len(sys.argv) != 6:
        sys.exit("usage: inv_census_run.py n k r restarts seed")
    try:
        n, k, r, restarts, seed = map(int, sys.argv[1:6])
    except ValueError:
        sys.exit("usage: inv_census_run.py n k r restarts seed")
    if n < 2 or n & (n - 1) or not 1 <= k < n or r < 1 or k + r > n or restarts < 0:
        sys.exit("usage: inv_census_run.py n k r restarts seed")
    rng = random.Random(seed)
    C = Census(n, k)
    P = C.p
    t = k + r
    best = []   # (size, label, w)
    seen = set()
    def record(label, w):
        L, mem, ap = describe(C, w, r)
        key = tuple(sorted(mem))
        if key in seen:
            return L
        seen.add(key)
        best.append((L, label, list(map(int, w)), mem, ap))
        best.sort(key=lambda z: -z[0])
        del best[40:]
        return L
    t0 = time.time()
    seeds = []
    for lab, w in rational_centres(C, r):
        seeds.append(lab, ) if False else seeds.append((lab, w))
    for c in range(1, 4):
        seeds.append(("product", product_centre(C, pow(C.pts[1], c, P))))
    # structured seeds as-is and hill-climbed
    for lab, w in seeds:
        record(lab, w)
        L, w2 = C.hill_climb(w, t, rng)
        record(lab + "+climb", w2)
    # anchored product seeds and random seeds
    for it in range(restarts):
        mode = it % 3
        if mode == 0:
            w = [rng.randrange(P) for _ in range(n)]
            lab = "random+climb"
        elif mode == 1:
            w = product_centre(C, pow(C.pts[1], rng.randrange(n), P))
            for y in rng.sample(range(n), rng.randrange(1, r + 2)):
                w[y] = rng.randrange(P)
            lab = "anchored-product+climb"
        else:
            lab0, w = seeds[rng.randrange(len(seeds))]
            w = list(w)
            for y in rng.sample(range(n), rng.randrange(1, 4)):
                w[y] = rng.randrange(P)
            lab = "perturbed-" + lab0 + "+climb"
        L, w2 = C.hill_climb(w, t, rng)
        record(lab, w2)
        if (it + 1) % 50 == 0:
            print(f"[{time.time()-t0:.0f}s] it {it+1}: best {best[0][0]} ({best[0][1]})", flush=True)
    with open(f"inv_census_n{n}_k{k}_r{r}.jsonl", "w") as f:
        for L, lab, w, mem, ap in best:
            f.write(json.dumps({'L': L, 'label': lab, 'w': w, 'agreement_sets': mem, 'apolar': ap}) + "\n")
    print("TOP:", [(b[0], b[1], b[4]['d1'], b[4]['b'], b[4]['G_split'], b[4]['G_roots'], b[4]['mult0'], b[4]['multinf']) for b in best[:10]])

if __name__ == "__main__":
    main()
