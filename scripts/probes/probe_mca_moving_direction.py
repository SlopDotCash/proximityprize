"""Check the moving direction construction from mca-moving-direction.md."""

from collections import defaultdict
from itertools import combinations
from math import comb, prod

from probe_mca_common_denominator import degree_at_most
from probe_padded_deep_mca import check, fit


def production():
    n = 2**30
    for rate in (2, 4, 8, 16):
        h = 256 * rate
        m = n // h
        k = n // rate
        d = 3*m + 1
        check(n % (2*h) == 0 and h >= 2*144+115, "roots and padding")
        check(2**144 >= 2*h*2**131, "common phase class")
        check(k == 256*m and 2*d + k <= n, "degree bounds")
        check(258*m + m - 1 == k + d - 2, "moving cofactor")
        check(n*comb(2**131, 2) < 2**38 * (2**254 - 2**131*n*n - 2*n), "collision cost")
        check(2**30 * 3**144 < comb(2**130, 2), "pairs with unique sums")
        print(f"1/{rate}: d={d:,}, minimum direction degree {d-1:,}")


def small():
    p, h, m, j, switches = 65537, 32, 2, 12, 12
    n, k = h*m, j*m
    alpha = pow(3, (p-1)//(2*h), p)
    grid = [pow(alpha, i, p) for i in range(n)]
    base = grid[::2]
    check(len(set(grid)) == n and pow(alpha, h, p) == p-1, "smooth control")
    pairs = [(base[2*i], base[(1-2*i) % h]) for i in range(switches)]
    rest = [y for y in base if all(y not in pair for pair in pairs)]
    check(len(rest) == h - 2*switches, "distinct pairs")
    extra = rest[:j+2-switches]
    pad = next(x for x in grid if pow(x, m, p) == rest[-1])
    classes = defaultdict(list)
    for bits in range(2**switches):
        mask = extra + [pair[(bits >> i) & 1] for i, pair in enumerate(pairs)]
        phase = prod(-alpha * pow(y, -1, p) for i, (y, _) in enumerate(pairs)
                     if (bits >> i) & 1) % p
        classes[phase].append(mask)
    masks = max(classes.values(), key=len)
    check(len(masks) >= 2**switches // (2*h), "phase bound")
    nodes = [0, alpha, -alpha]
    values = {tuple(prod(a-y for y in mask) % p for a in nodes) for mask in masks}
    check(len(values) == 1, "three fixed values")
    fixed = next(iter(values))

    def denom(x):
        y = pow(x, m, p)
        return y * (y*y-alpha*alpha) % p

    def center(x):
        b = fit(nodes, fixed, pow(x, m, p), p)
        return (x-pad) * b * pow(denom(x), -1, p) % p

    def loc(mask, x):
        return (x-pad) * prod(pow(x, m, p)-y for y in mask) % p

    for z in range(2, p):
        if z in grid or not denom(z):
            continue
        labels = [loc(mask, z)*pow(denom(z), -1, p) % p for mask in masks]
        if len(set(labels)) == len(masks) and all((z-pow(t, -1, p)) % p not in grid
                                                  for t in labels):
            break
    else:
        raise ArithmeticError("no separating point")
    w = {x: center(x) for x in grid}
    u = {x: (w[x]-center(z))*pow(x-z, -1, p) % p for x in grid}
    v = {x: (w[x]+pow(x-z, -1, p)) % p for x in grid}
    check(all(((x-z)*v[x]-(x-z)**2*u[x]-(x-z)*center(z)-1) % p == 0
              for x in grid), "moving relation")
    check(degree_at_most(grid, [u, v], k, 3*m+1, p), "denominator degree")
    check(not degree_at_most(grid, [v], k, 3*m, p), "direction degree")
    check(degree_at_most(grid, [u], k, 3*m, p), "shortest direction")
    check(not degree_at_most(grid, [u], k, 3*m-1, p), "shortest direction minimum")
    supports = []
    for mask, t in zip(masks, labels):
        sites = [x for x in grid if x == pad or pow(x, m, p) in mask]
        check(len(sites) == k+3*m-1, "marked agreements")
        folded = [(u[x]+t*v[x]) % p for x in sites]
        check(all(fit(sites[:k], folded[:k], x, p) == a
                  for x, a in zip(sites[k:], folded[k:])), "folded message")
        check(any(fit(sites[:k], [v[x] for x in sites[:k]], a, p) != v[a]
                  for a in sites[k:]), "direction")
        supports.append(sites)
    counts = defaultdict(int)
    for a, b in combinations(supports, 2):
        counts[tuple(sorted(a+b))] += 1
    repeated = sum(c for c in counts.values() if c > 1)
    check(repeated > 0, "no repeated sums")
    print(f"F_{p}: {len(labels)} bad labels, {repeated} pairs with repeated sums, "
          f"d={3*m+1}, shortest direction degree {3*m}")


if __name__ == "__main__":
    production()
    small()
