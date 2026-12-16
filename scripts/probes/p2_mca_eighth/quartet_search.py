r"""Exhaustive search for SATURATED planar quartets on mu_n over C, via the two-full pencils
they force.

Objects.  Four polynomial pairs W_0..W_3 in K[X]^2 of degree <= D (coordinates), no three
collinear over K(X).  Meeting excess Q = sum_x (largest block of equal values at x) - 1).  The
four triangle determinants have degree <= 2D; summing their orders of vanishing gives Q <= 4D,
with equality ("saturation") iff every excess site is a simple double site (exactly one pair
of heads agrees there) and every triangle determinant has all its 2D roots at the double sites
of that triangle.  Then the double sites split into six disjoint classes E_ij (heads i, j agree),
with |E_01| = |E_23| = e1, |E_02| = |E_13| = e2, |E_03| = |E_12| = e3, e1 + e2 + e3 = 2D.

Six-pencil lemma (WRITTEN PROOF in docs/research/proximity-gap/p2-mca-eighth-window.md, and the
evaluation identity is the Lean theorem SaturatedQuartetPencils.ratio_on_class).  Put
W_0 = 0, A = W_1, B = W_2, C = W_3, delta_3 = det(A,B), delta_2 = det(A,C), delta_1 = det(B,C),
delta_0 = det(B-A, C-A) = delta_1 - delta_2 + delta_3.  At saturation
delta_3 = k3 L01 L02 L12, delta_2 = k2 L01 L03 L13, delta_1 = k1 L02 L03 L23,
delta_0 = k0 L12 L13 L23 (L_ij the locator of E_ij).  Evaluating delta_0 = delta_1 - delta_2 +
delta_3 at x in E_01 gives k0 L13 L12 (x) = k1 L02 L03 (x): the locator ratio
Z_{E02 u E03} / Z_{E12 u E13} is constant on E_01.  So E_01 lies in one fibre of a degree-(2D-e1)
pencil whose two other fibres are full: a TWO-FULL pencil (2D-e1, 2D-e1, >= e1).  The same holds
for each of the six classes (class E_ij: full fibres N(i) minus E_ij and N(j) minus E_ij).

Search (complete over C, given a complete two-full census).  WLOG e1 = max(e1,e2,e3).  Pencils
for E_01 and for E_23 both have degree m = e2 + e3, full fibres
  P01: F1 = E02 u E03, F2 = E12 u E13 (third fibre contains E01),
  P23: F1' = E03 u E13, F2' = E02 u E12 (third fibre contains E23),
with the same union and crossing intersections |F1 n F1'| = e3, |F1 n F2'| = e2,
|F2 n F1'| = e2, |F2 n F2'| = e3.  We take P01 from a list of class representatives (affine
group i -> t i + b, t odd, which acts on characteristic-0 configurations by rotation and
Galois), and P23 from the full orbits of all classes with the same union.  For every crossing
pair and every choice of E01, E23 inside the third fibres, the linear system for one coordinate
(unknowns f1, f2, f3 of degree <= D; conditions f1 = 0 on E01, f2 = 0 on E02, f3 = 0 on E03,
f1 = f2 on E12, f1 = f3 on E13, f2 = f3 on E23) must have nullity >= 2 (two independent
coordinates).  Nullity over F_p (p = 1 mod n) is >= nullity over Q(zeta_n), so a
characteristic-0 quartet always passes; candidates that pass are reported for certification.

Pruning (exact, field-independent).  Before the rank check every candidate must pass the four
remaining necessary conditions of the six-pencil lemma, evaluated modulo p: on E02 the ratio
Z_{E23 u E12} / Z_{E01 u E03} is constant, on E13 the ratio Z_{E03 u E23} / Z_{E01 u E12}, on E03
the ratio Z_{E23 u E13} / Z_{E01 u E02}, on E12 the ratio Z_{E02 u E23} / Z_{E01 u E13}.  These hold
over every field for every saturated quartet (Lean: SaturatedQuartetSixPencils.six_pencils), so
the pruning loses no characteristic-0 (or F_p) solution.

usage: python3 quartet_search.py n D e1 e2 e3 census1.json [census2.json ...]
"""
import sys, json, itertools, re, time

P = 2013265921  # 15 * 2^27 + 1, primitive root 31


def prim_root_of_unity(n):
    g = pow(31, (P - 1) // n, P)
    assert pow(g, n, P) == 1 and pow(g, n // 2, P) != 1
    return g


def mask(s):
    m = 0
    for i in s:
        m |= 1 << i
    return m


def bits(m):
    out = []
    i = 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def rank_mod(rows, ncols):
    A = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(A)):
            if A[i][c] % P:
                piv = i
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], P - 2, P)
        A[rk] = [(x * inv) % P for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % P:
                f = A[i][c]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[rk])]
        rk += 1
        if rk == len(A):
            break
    return rk


def nullity(n, D, g, E):
    """E: dict pair -> list of sites; unknown order f1 (D+1), f2, f3."""
    pw = [[pow(g, (x * i) % n, P) for i in range(D + 1)] for x in range(n)]
    rows = []
    z = [0] * (D + 1)
    for (i, j), S in E.items():
        for x in S:
            v = pw[x]
            neg = [(-a) % P for a in v]
            blocks = {1: z, 2: z, 3: z}
            blocks = dict(blocks)
            if i == 0:
                blocks[j] = v
            else:
                blocks[i] = v
                blocks[j] = neg
            rows.append(blocks[1] + blocks[2] + blocks[3])
    rk = rank_mod(rows, 3 * (D + 1))
    return 3 * (D + 1) - rk, len(rows), rk


def ratio_constant(gp, num, den, test):
    """Z_num / Z_den constant on test (all products mod P, cross-multiplied)."""
    vals = []
    for x in test:
        a = 1
        for y in num:
            a = a * (gp[x] - gp[y]) % P
        b = 1
        for y in den:
            b = b * (gp[x] - gp[y]) % P
        vals.append((a, b))
    a0, b0 = vals[0]
    return all((a * b0 - a0 * b) % P == 0 for a, b in vals[1:])


def load_classes(files, n, m, tmin):
    out = []
    shards = {}
    for fn in files:
        try:
            with open(fn, encoding="utf-8") as handle:
                d = json.load(handle)
        except (OSError, ValueError) as error:
            sys.exit(f"cannot read census JSON {fn}: {error}")
        # The search is exhaustive only over a complete census of mu_n at
        # this degree: refuse a census that is incomplete (a leaf exceeded
        # the enumeration cap), for another board, enumerated only above
        # the needed third-fibre size, or without this pencil degree,
        # instead of silently searching the classes that happen to be present.
        stats = d.get("stats") if isinstance(d, dict) else None
        if (not isinstance(d, dict) or d.get("n") != n
                or type(d.get("tmin")) is not int or d["tmin"] > tmin
                or not isinstance(d.get("degrees"), list)
                or m not in d["degrees"]
                or not isinstance(stats, dict) or stats.get("extended") != 0
                or not isinstance(d.get("classes"), list)):
            sys.exit(f"{fn}: not a complete mu_{n} census at degree {m} with "
                     f"|A3| >= {tmin} (need n={n}, tmin <= {tmin}, {m} in "
                     f"degrees, stats.extended == 0)")
        shard = re.search(r"_p(\d+)of(\d+)\.json$", fn)
        if shard:
            shards.setdefault(fn[:shard.start()], set()).add(
                (int(shard.group(1)), int(shard.group(2))))
        for entry in d["classes"]:
            # A parseable census can still hold entries that are not
            # [fibres, m, c] triples or whose recorded sizes are not
            # integers; refuse those cleanly instead of tracebacking on
            # the unpack or the size comparison below.
            if not isinstance(entry, (list, tuple)) or len(entry) != 3:
                sys.exit(f"{fn}: census class entries must be [fibres, m, c] triples")
            fib, mm, c = entry
            if type(mm) is not int or type(c) is not int:
                sys.exit(f"{fn}: census class recorded (m, c) must be integers, "
                         f"got ({mm!r}, {c!r})")
            # Recompute the fibre sizes instead of trusting the recorded
            # (mm, c): a mis-recorded c silently drops or admits a class.
            if (not isinstance(fib, list) or len(fib) != 3
                    or any(not isinstance(f, list)
                           or any(type(x) is not int or not 0 <= x < n for x in f)
                           for f in fib)):
                sys.exit(f"{fn}: census class fibres must be three site lists in [0, {n})")
            sites = [x for f in fib for x in f]
            if (len(set(sites)) != len(sites)
                    or sorted(len(f) for f in fib) != sorted([mm, mm, c])):
                sys.exit(f"{fn}: census class fibres do not match recorded (m, c) = ({mm}, {c})")
            if mm != m or c < tmin:
                continue
            out.append([tuple(f) for f in fib])
    for prefix, parts in shards.items():
        totals = {total for _, total in parts}
        if len(totals) != 1 or {pid for pid, _ in parts} != set(range(totals.pop())):
            sys.exit(f"{prefix}: census shards are incomplete: have "
                     f"{sorted(parts)}, need every p<pid>of<nproc> shard")
    # dedupe
    seen = set()
    res = []
    for f in out:
        k = tuple(sorted(f))
        if k not in seen:
            seen.add(k)
            res.append(f)
    return res


def oriented(fib, m):
    """all (F1, F2, A3) choices: A3 any fibre of size >= ... with F1, F2 the two full fibres"""
    res = []
    for k in range(3):
        third = fib[k]
        rest = [fib[i] for i in range(3) if i != k]
        if len(rest[0]) != m or len(rest[1]) != m:
            continue
        res.append((rest[0], rest[1], third))
        res.append((rest[1], rest[0], third))
    return res


def main():
    if len(sys.argv) < 7:
        sys.exit("usage: quartet_search.py n D e1 e2 e3 census1.json [census2.json ...]")
    try:
        n, D, e1, e2, e3 = map(int, sys.argv[1:6])
    except ValueError:
        sys.exit("usage: quartet_search.py n D e1 e2 e3 census1.json [census2.json ...]")
    files = sys.argv[6:]
    if not (e1 + e2 + e3 == 2 * D and e1 >= e2 >= e3):
        sys.exit("usage: quartet_search.py n D e1 e2 e3 census1.json [census2.json ...] "
                 "(requires e1 + e2 + e3 == 2 * D and e1 >= e2 >= e3)")
    if n < 2 or (P - 1) % n or D < 1 or e3 < 0 or e1 > n or len(set(files)) != len(files):
        sys.exit("usage: quartet_search.py n D e1 e2 e3 census1.json [census2.json ...]")
    m = e2 + e3
    g = prim_root_of_unity(n)
    classes = load_classes(files, n, m, e1)
    print(f"n={n} D={D} pattern=({e1},{e2},{e3}) pencil degree m={m}: {len(classes)} census classes with |A3|>={e1}")
    affine = [(t, b) for t in range(1, n, 2) for b in range(n)]
    # index of all explicit (F1,F2,A3) by union mask
    by_union = {}
    for ci, fib in enumerate(classes):
        for (F1, F2, A3) in oriented(fib, m):
            for (t, b) in affine:
                f1 = mask((t * x + b) % n for x in F1)
                f2 = mask((t * x + b) % n for x in F2)
                a3 = mask((t * x + b) % n for x in A3)
                by_union.setdefault(f1 | f2, set()).add((f1, f2, a3))
    print(f"  explicit oriented pencils indexed: {sum(len(v) for v in by_union.values())} in {len(by_union)} unions")
    t0 = time.time()
    checked = 0
    crossings = 0
    pruned = 0
    gp = [pow(g, x, P) for x in range(n)]
    hits = []
    for ci, fib in enumerate(classes):
        for (F1, F2, A3) in oriented(fib, m):
            f1, f2, a3 = mask(F1), mask(F2), mask(A3)
            for (g1, g2, b3) in by_union.get(f1 | f2, ()):
                Y = f1 & g1
                U = f1 & g2
                V = f2 & g1
                Z = f2 & g2
                if not (bin(Y).count("1") == e3 and bin(U).count("1") == e2 and
                        bin(V).count("1") == e2 and bin(Z).count("1") == e3):
                    continue
                crossings += 1
                A3s = bits(a3)
                B3s = bits(b3)
                for E01 in itertools.combinations(A3s, e1):
                    me01 = mask(E01)
                    for E23 in itertools.combinations(B3s, e1):
                        if mask(E23) & me01:
                            continue
                        E = {(0, 1): list(E01), (0, 2): bits(U), (0, 3): bits(Y),
                             (1, 2): bits(Z), (1, 3): bits(V), (2, 3): list(E23)}
                        if not (ratio_constant(gp, E[(2, 3)] + E[(1, 2)], E[(0, 1)] + E[(0, 3)], E[(0, 2)]) and
                                ratio_constant(gp, E[(0, 3)] + E[(2, 3)], E[(0, 1)] + E[(1, 2)], E[(1, 3)]) and
                                ratio_constant(gp, E[(2, 3)] + E[(1, 3)], E[(0, 1)] + E[(0, 2)], E[(0, 3)]) and
                                ratio_constant(gp, E[(0, 2)] + E[(2, 3)], E[(0, 1)] + E[(1, 3)], E[(1, 2)])):
                            pruned += 1
                            continue
                        nul, nrows, rk = nullity(n, D, g, E)
                        checked += 1
                        if nul >= 2:
                            from quartet_verify import analyse
                            Es = {f"{i}{j}": s for (i, j), s in E.items()}
                            r = analyse(n, D, Es)
                            planar = all(v >= 0 for v in r["triangle_degrees"].values())
                            hits.append({"E": Es, "nullity": nul, "planar": planar,
                                         "triangle_degrees": r["triangle_degrees"], "excess": r["excess"]})
                            if planar:
                                print("  PLANAR HIT", E, "nullity", nul, r, flush=True)
    npl = sum(1 for h in hits if h["planar"])
    print(f"  pruned by the four other pencil conditions: {pruned}")
    print(f"  crossing pairs {crossings}, systems checked {checked}, nullity>=2: {len(hits)}, "
          f"planar (all four triangle determinants nonzero): {npl}, time {time.time()-t0:.1f}s")
    with open(f"quartets_n{n}_D{D}_{e1}{e2}{e3}.json", "w") as f:
        json.dump({"n": n, "D": D, "pattern": [e1, e2, e3], "classes": len(classes),
                   "crossings": crossings, "pruned": pruned, "checked": checked, "hits": hits}, f)


if __name__ == "__main__":
    main()
