"""Check the three-region obstruction with integer arithmetic and a smooth control."""

from itertools import combinations
from math import comb

from probe_mca_common_denominator import degree_at_most, rank
from probe_padded_deep_mca import check, evaluate, fit, locator


def production():
    n = 2**30
    cases = [
        (2, 512, 532676608, 357913942, 178956971),
        (4, 512, 801112064, 536870912, 268435456),
        (8, 512, 935329792, 626349398, 313174699),
        (16, 1024, 1004535808, 671088640, 335544320),
    ]
    for rate, h, e, d, low in cases:
        k, m, j, b = n // rate, n // h, h // rate, h.bit_length() - 1
        rem = n - k + 1
        sizes = [rem * (i + 1) // 3 - rem * i // 3 for i in range(3)]
        check(low == min(sizes) and d == rem - max(sizes), "three blocks")
        check(3 * d + 1 + 2 * k > 2 * n and k + d <= n, "degree ceiling")
        check(2**b == h and 8 * b < h and 4 * b <= j - 1, "binary corrections")
        full = j - 1 + (h - j) // 3 - 1
        check(comb(full - 2*b - 1, j + 1 - b) > 2**129, "population")
        check(n*j*comb(2**129, 2) < 2**44 * (2**254-h), "joint collision cost")
        check(e == n - (j+2)*m and e == n-k-2*m, "agreement count")
        print(f"1/{rate}: errors {e:,}, maximum degree {d:,}, relation bound {low:,}")


def no_short_relation(grid, u, v, k, low, p):
    # Evaluate columns for all coefficients of a,b,c in au+bv-c.
    matrix = [[w[x] * pow(x, j, p) % p for w in (u, v) for j in range(low)]
              + [pow(x, j, p) for j in range(k + low - 1)] for x in grid]
    return rank(matrix, p) == 3 * low + k - 1


def small():
    p, n, k, m = 65537, 64, 16, 2
    h, j, rem = n // m, k // m, n - k + 1
    d, low = 2 * rem // 3, rem // 3
    gen = pow(3, (p-1)//n, p)
    # Consecutive positions are in the same power fiber.
    grid = [pow(gen, i+h*a, p) for i in range(h) for a in range(m)]
    check(len(set(grid)) == n and pow(gen, n, p) == 1, "smoothness")
    base = [pow(grid[m*i], m, p) for i in range(h)]
    common = grid[:k-1]
    padding = common[-(m-1):]
    big, pad = locator(common, p), locator(padding, p)
    blocks = [set(grid[k-1+rem*i//3:k-1+rem*(i+1)//3]) for i in range(3)]
    regions = [set(common) | block for block in blocks]
    u0 = {x: evaluate(big, x, p) * (x in blocks[1]) for x in grid}
    v0 = {x: evaluate(big, x, p) * (x in blocks[2]) for x in grid}
    y = {x: pow(x, m, p) for x in grid}
    z = next(a for a in range(2, p) if a not in base)
    v1 = {x: evaluate(pad, x, p) * pow(y[x] - z, -1, p) % p for x in grid}
    u1 = {x: v1[x] * (pow(y[x], j+2, p) + 1) * pow(y[x], -1, p) % p for x in grid}
    for eps in range(1, p):
        u = {x: (u0[x] + eps*u1[x]) % p for x in grid}
        v = {x: (v0[x] + eps*v1[x]) % p for x in grid}
        if (not degree_at_most(grid, [u, v], k, d-1, p)
                and no_short_relation(grid, u, v, k, low, p)):
            break
    else:
        raise ArithmeticError("no perturbation preserves both obstructions")
    check(degree_at_most(grid, [u, v], k, d, p), "missing degree ceiling")
    cover = {x: set() for x in grid}
    for region in regions:
        pool = [i for i, a in enumerate(base) if i != j-1 and
                all(x in region for x in grid if y[x] == a)]
        for fixed in range(h):
            for free in combinations(set(pool) - {fixed}, j + 1):
                if (fixed + sum(free)) % h:
                    continue
                mask = [base[i] for i in (*free, fixed)]
                sites = sorted(x for x in region if x in padding or y[x] in mask)
                if len(sites) < (j+2)*m:
                    continue
                loc = locator(mask, p)
                check(loc[0] == 1, "mask product")
                scalar = evaluate(loc[1:-1], z, p)
                folded = [(u[x] + scalar*v[x]) % p for x in sites]
                check(all(fit(sites[:k], folded[:k], x, p) == value
                          for x, value in zip(sites[k:], folded[k:])), "folded message")
                check(any(fit(sites[:k], [v[x] for x in sites[:k]], a, p) != v[a]
                          for a in sites[k:]), "joint explanation")
                for x in sites:
                    cover[x].add(scalar)
    minimum = min(map(len, cover.values()))
    check(minimum > 1, "an uncovered or singly covered point")
    print(f"F_{p}: {n} sites, degree {d}, no relation below {low}, "
          f"minimum labels through one site {minimum}, perturbation {eps}")


if __name__ == "__main__":
    production()
    small()
