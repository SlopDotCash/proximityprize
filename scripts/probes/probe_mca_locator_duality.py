"""Check the omitted-point certificates in mca-locator-duality.md, section 6."""

from itertools import combinations
from math import prod

from probe_padded_deep_mca import BLS, check


def inverse(x, p):
    check(x % p != 0, "nonzero divisor")
    return pow(x, -1, p)


def vanisher(roots, x, p):
    value = 1
    for r in roots:
        value = value * (x - r) % p
    return value


def replay(p, g, n, d, b, z, *, exhaustive):
    check(n % d == 0 and b >= 4 and d >= b, "degree and fiber hypotheses")
    check(b * d + z <= n, "room for the common zeros")
    root = pow(g, (p - 1) // n, p)
    check(pow(root, n, p) == 1 and pow(root, n // 2, p) == p - 1, "grid order")
    r = [pow(root, i, p) for i in range(b)]
    t = [pow(x, d, p) for x in r]
    check(len(set(t)) == b, "different labels")
    k = z + (b - 3) * d + 1
    score = z + (b - 1) * (d - 1)
    check(k - 1 < z + (b - 2) * d < score, "direction has forbidden degree")
    check(score - k == 2 * d - b, "excess")
    c = [inverse(vanisher((a for a in r if a != x), x, p), p) for x in r]
    for j in range(b):
        moment = sum(a * pow(x, j, p) for a, x in zip(c, r)) % p
        check(moment == int(j == b - 1), "omitted-point interpolation moments")

    def data(x):
        y = pow(x, d, p)
        # D_i is the geometric sum, including its removable value at r_i.
        D = [
            ((y - u) * inverse(x - a, p) if x != a else d * pow(a, d - 1, p)) % p
            for a, u in zip(r, t)
        ]
        c0 = sum(ci * q for ci, q in zip(c, D)) % p
        c1 = sum(ci * q * ti for ci, q, ti in zip(c, D, t)) % p
        # Invert the three constant moments using the quadratic Lagrange basis.
        poly = [0] * b
        for i in range(3):
            u, v = t[(i + 1) % 3], t[(i + 2) % 3]
            poly[i] = ((c1 + (y - u - v) * c0)
                       * inverse((t[i] - u) * (t[i] - v), p)) % p
        a = [(ci + (x - ri) * pi) % p for ci, ri, pi in zip(c, r, poly)]
        q = [ai * di % p for ai, di in zip(a, D)]
        check(sum(q) % p == sum(qi * ti for qi, ti in zip(q, t)) % p == 0, "relations")
        check(sum(ai * vanisher((u for u in r if u != ri), x, p)
                  for ai, ri in zip(a, r)) % p == 1, "cleared residue identity")
        if x in r:
            i = r.index(x)
            check(a[i] == c[i] != 0, "the omitted point forces this label")
        return y, q

    if not exhaustive:
        check(k == 2**29 and score == 570425310, "BLS score")
        for x in r + [0, 2, 3, 7, p - 1, pow(root, b, p)]:
            data(x)
        print(f"BLS compressed checks passed for {b} labels at score {score}")
        return

    grid = {pow(root, j, p) for j in range(n)}
    blocks = [{x for x in grid if x**d % p == ti} - {ri} for ti, ri in zip(t, r)]
    check(all(len(block) == d - 1 for block in blocks), "retained block lengths")
    common = set(sorted(grid - set.union(*blocks) - set(r))[:z])
    used = common | set.union(*blocks)
    unused = grid - used
    masks = [used - block for block in blocks]
    check(all(len(a & h & j) == k - b + 2 for a, h, j in combinations(masks, 3)),
          "no triple with k-1 hits")
    check(n < p and k + score < p, "enough points for polynomial identity testing")
    for x in range(p):
        y, q = data(x)
        scale = vanisher(common, x, p)
        u = -scale * (y**(b - 1) - sum(t) * y**(b - 2)) % p
        v = -scale * y**(b - 2) % p
        f = [(scale * prod(y - tj for tj in t if tj != ti) + u + ti * v) % p for ti in t]
        if x in unused:
            v = 0
            u = next(a for a in range(p) if a not in f)
        if x in grid:
            check(all((x in mask) == ((u + ti * v - fi) % p == 0)
                      for mask, ti, fi in zip(masks, t, f)), "full masks")
        check(vanisher(unused, x, p) * sum(qi * fi for qi, fi in zip(q, f)) % p ==
              vanisher(grid, x, p), "message sum equals the grid vanisher")
    print(f"All {p} inputs passed for {b} labels at score {score} and dimension {k}")


def main():
    for b in (4, 6, 8):
        replay(257, 3, 128, 8, b, 7, exhaustive=True)
    replay(BLS, 7, 2**30, 2**24, 34, 2**24 - 1, exhaustive=False)


if __name__ == "__main__":
    main()
