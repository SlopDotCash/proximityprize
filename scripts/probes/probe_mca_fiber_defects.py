"""A three-hole family with a movable extra and a genuine obstruction to descent."""
from itertools import product

from probe_padded_deep_mca import BLS as P, check

D = 4
ROOT = pow(7, (P - 1) // 16, P)
GRID = tuple(pow(ROOT, j, P) for j in range(16))
BLOCKS = tuple(GRID[j::4] for j in range(4))
LABELS = range(5)


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            a = row[i] % P
            if not a:
                continue
            if i not in pivots:
                inv = pow(a, -1, P)
                pivots[i] = [b * inv % P for b in row]
                break
            row = [(b - a * c) % P for b, c in zip(row, pivots[i])]
    return len(pivots)


def dd(a, x):
    return sum(a**i * x**(D-1-i) for i in range(D)) % P


def check_placement(a, b, c, z):
    # Normalize the three divided differences at the extra site z.
    inv = {s: pow(dd(s, z), -1, P) for s in (a, b, c)}
    data = {}
    masks = [[] for _ in LABELS]
    for j, block in enumerate(BLOCKS):
        for x in block:
            ha, hb, hc = (dd(s, x) * inv[s] % P for s in (a, b, c))
            f = (0, 0, hc, 3 * (hc - ha) * pow(2, -1, P) % P, 3 * (hc - hb) % P)
            hits = ({0, 2, 3}, {1, 2, 4}, {0, 1, 2}, {3, 4})[j]
            hits -= {s for s, r in enumerate((a, b, c)) if x == r}
            if x == z:
                hits.update((0, 1))
            u, v = sorted(hits)[:2]
            slope = (f[v] - f[u]) * pow(v - u, -1, P) % P
            intercept = (f[u] - u * slope) % P
            check({i for i in LABELS if (f[i] - intercept - i * slope) % P == 0}
                  == hits, "unintended hit or missed label")
            data[x] = slope
            for i in hits:
                masks[i].append(x)

    check([len(m) for m in masks] == [8, 8, 11, 8, 8], "full scores")
    for mask in masks:
        check(rank([[pow(x, i, P) for i in range(D)] + [data[x]]
                    for x in mask]) == D+1, "genuineness")

    # Unknowns are the received rows and the five cubic messages.
    rows = []
    for t, mask in enumerate(masks):
        for x in mask:
            row = [0] * (32 + len(LABELS)*D)
            k = GRID.index(x)
            row[k], row[k+16] = 1, t
            for i in range(D):
                row[32+t*D+i] = -pow(x, i, P)
            rows.append(row)
    check(rank(rows) == 43, "dimension after subtracting the global pairs")
    check(rank([[dd(s, x) for s in (a, b, c)] for x in GRID]) == 3,
          "independent residual cubics")
    # At z the extra tests are f3(z) = f4(z) = 0 in these coordinates.
    check(rank([[-1, 0, 1], [0, -1, 1]]) == 2, "extra rank")


def main():
    check(len(set(GRID)) == 16, "smooth grid")
    count = 0
    for sites in product(*BLOCKS):
        check_placement(*sites)
        count += 1
    print(f"All {count} placements passed. Full scores 8,8,11,8,8 and rank 43/52.")
    a, c, x, z = GRID[:4]
    new = BLOCKS[0][1]

    def ratio(a):
        return (dd(a, x) * dd(c, z) * pow(dd(c, x)*dd(a, z), -1, P)) % P

    check(ratio(new) != ratio(a), "two extras block one independent move")
    print("Moving just one corner changes the rectangular invariant.")
    check(248 * 16912 < 2**22 and 249 * 16912 <= 5 * 2**22, "simultaneous support")
    check((2 * (256 - 133)) // (133 - 128) == 49, "quotient rank")
    check(1 + 2450*49 == 120051, "production count")


if __name__ == "__main__":
    main()
