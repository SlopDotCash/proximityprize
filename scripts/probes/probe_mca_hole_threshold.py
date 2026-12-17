"""A full small-field-size analogue of the 241-label hole circuit, in the BLS field."""
from math import prod

from probe_mca_fiber_defects import rank
from probe_padded_deep_mca import BLS as P, check, evaluate, locator

D, S, K, L = 32, 16, 8, 13
ROOT = pow(7, (P-1)//(D*S), P)
G = [pow(ROOT, j, P) for j in range(D*S)]
FIBERS = [G[j::S] for j in range(S)]
Y = [pow(f[0], D, P) for f in FIBERS]
LABELS = range(L)


def inv(x):
    return pow(x, -1, P)


def solve(left, right):
    """Simultaneous exact square solve with several right-hand sides."""
    m = len(left)
    mat = [list(a)+list(b) for a, b in zip(left, right)]
    for j in range(m):
        pivot = next(t for t in range(j, m) if mat[t][j] % P)
        mat[j], mat[pivot] = mat[pivot], mat[j]
        c = inv(mat[j][j])
        mat[j] = [c*v % P for v in mat[j]]
        for i in range(m):
            if i != j:
                t = mat[i][j]
                mat[i] = [(v-t*w) % P for v, w in zip(mat[i], mat[j])]
    return [r[m:] for r in mat]


def weights(groups):
    union = set().union(*groups)
    check(len(union) == D+1, "one more than a basis")
    return {a: inv(prod(a-b for b in union if a != b) % P) for a in union}


def fraction(x, group, values):
    return sum(values[a]*inv(x-a) for a in group) % P


def vectors(groups, values):
    return [[sum(values[a]*pow(a, D-1-k, P) for a in h) % P for k in range(D)]
            for h in groups]


def exchange():
    groups = [set(f[:2 if i < 6 else 3]) for i, f in enumerate(FIBERS[:L])]
    values = weights(groups)
    fixed = range(4)
    z = next(x for x in FIBERS[4] if x not in groups[4]
             and all(fraction(x, groups[j], values) for j in fixed))
    for w in sorted(set().union(*groups[6:])):
        changed = [h-{w} for h in groups]
        changed[4].add(z)
        new = weights(changed)
        for j in fixed:
            old_z = fraction(z, groups[j], values)
            for x in G:
                if x not in groups[j] and x != z:
                    old_x = fraction(x, groups[j], values)
                    new_x = fraction(x, groups[j], new)
                    check(((x-z)*new_x-(x-w)*old_x+(z-w)*old_z) % P == 0, "exchange")
        v = vectors(changed, new)
        if all(any(evaluate(g, x, P) for g in v) for x in G):
            return changed, v
    raise ArithmeticError("no good exchange")


def main():
    check(len(set(G)) == D*S and len(set(Y)) == S, "distinct roots and fibers")
    holes, v = exchange()
    check(all(sum(col) % P == 0 for col in zip(*v)), "barycentric dependence")
    vand = [[pow(a, k, P) for k in range(D)] for h in holes for a in h]
    check(rank(vand) == D, "one relation among the allowed discrepancies")

    # Here the quotient degrees are below 6, so the pair has 12 coefficients.
    t = [j+1 for j in LABELS]
    m = [[c*pow(Y[j], r, P) % P for c in (1, t[j]) for r in range(6)] for j in LABELS]
    check(all(rank(m[:i]+m[i+1:]) == L-1 for i in LABELS), "maximal minors")
    c = [a[0] for a in solve(list(zip(*m[:-1])), [[-z] for z in m[-1]])]+[1]
    rhs = [[w*inv(s) % P for w in row] for s, row in zip(c, v)]
    sol = solve(m[:-1], rhs[:-1])
    for i in LABELS:
        check([sum(a*z for a, z in zip(m[i], col)) % P for col in zip(*sol)]
              == rhs[i], "crossing solution")
    p, q = sum(sol[:6], []), sum(sol[6:], [])
    common = locator(Y[14:], P)
    scores = [0]*L
    genuine = [False]*L
    for ix, block in enumerate(FIBERS):
        for x in block:
            a, b = evaluate(p, x, P), evaluate(q, x, P)
            check(b != 0, "direction never vanishes on the grid")
            zc = evaluate(common, Y[ix], P)
            total = 0
            for i in LABELS:
                msg = zc*(a+t[i]*b) % P if i < 7 else 0
                word = zc*(a+t[i]*b) % P if 7 <= ix < 14 else 0
                hit = msg == word
                core = ix >= 14 or ((ix < 7) != (i < 7))
                check(hit == (core or (i == ix and x not in holes[i])), "full mask")
                if hit and not core and zc*b % P:
                    genuine[i] = True
                scores[i] += hit
                total += hit
            check(total >= 2, "double coverage")
    check(all(genuine) and all(scores[i] == 10*D-len(holes[i]) for i in LABELS), "scores")
    print(f"Grid {len(G)}: {L} genuine labels, scores {min(scores)} to {max(scores)}, "
          f"{D+1} holes, zero extras, compatible dimension one modulo global pairs.")
    d = 2**22
    check(241*17403 < d and 182*17404 + 59*17403 == d+1, "first dependence")
    check(2*(2*17403-1) < 182*17404 and 17403+4*17402 < d, "exchange budget")
    check(242*2**30*28921+241*120+241**2 < 2**53 < P, "field budget")
    check(133*d-17404 == 557825028, "production score")
    print("Production support, hole allocation, exchange, score and polynomial avoidance passed.")


if __name__ == "__main__":
    main()
