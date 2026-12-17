"""Direct rank and deletion tests for the two sharp locator constructions."""

from itertools import combinations
from math import comb

from probe_padded_deep_mca import BLS, check, evaluate, locator

F = 65537
N, K, J = 32, 16, 3
A = K + J
SIZE = N + 1 - 4 * J
G = tuple(pow(3, (F - 1) // N * i, F) for i in range(N))


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                inv = pow(a, -1, F)
                pivots[i] = [b * inv % F for b in row]
                break
            row = [(b - a * c) % F for b, c in zip(row, pivots[i])]
    return len(pivots)


def choose_shift(h, sites):
    for z in range(F):
        values = {x: pow(x - z, h - 1, F) for x in G}
        if len(set(values.values())) != N:
            continue
        if all(locator(((x - z) % F for x in group), F)[h - 2]
               for group in combinations(sites, 2 * h - 4)):
            return values
    raise ArithmeticError("no shift found")


def two_classes():
    h = K - 2 * J + 2
    common = G[:K-h]
    u = G[K-h:K-h+(K+h)//2]
    v = G[K-h+len(u):]
    chosen = u[:SIZE//2] + v[:SIZE-SIZE//2]
    p = choose_shift(h, chosen)
    Z = locator(common, F)
    w = {}
    for x in G:
        s = evaluate(Z, x, F) if x in v else 0
        w[x] = (s * p[x] % F, s)
    # The second entry records the coefficient of X^(K-1) in the message.
    requests = []
    for x in chosen:
        t = -p[x] % F
        message = {r: (evaluate(Z, r, F) * (p[r] + t) if x in u else 0) % F for r in G}
        requests.append((t, int(x in u), message))
    return w, requests


def three_classes():
    d = N // 4
    h = d - J + 1
    y = sorted({pow(x, d, F) for x in G})
    blocks = [[x for x in G if pow(x, d, F) == z] for z in y]
    common = blocks[3][:J-1]
    marks = blocks[3][J-1:]
    chosen = [(j, blocks[j][0]) for j in range(3)]
    check(len(chosen) == h - 3, "distribution of the private markers")
    p = choose_shift(h, marks + [x for _, x in chosen])
    Z = locator(common, F)
    slopes = [(sum(y[:3]) - y[j]) % F for j in range(3)]

    def line(j, r):
        a, b = (y[i] for i in range(3) if i != j)
        return (slopes[j] * r - a * b) % F

    def offset(j, r):
        return (line(j, r) - line(0, r)) % F

    def request(j, t):
        f = {x: evaluate(Z, x, F) * offset(j, pow(x, d, F)) * (p[x] + t) % F for x in G}
        return t, (slopes[j] - slopes[0]) % F, f

    w = {}
    for x in G:
        r = pow(x, d, F)
        s = evaluate(Z, x, F) * (r*r - line(0, r)) % F
        w[x] = (s * p[x] % F, s)
    requests = [request(j, -p[x] % F) for j, x in chosen]
    nu = [offset(j, y[3]) for j in range(3)]
    beta = next(v for v in range(F) if v not in nu)
    forbidden = {-p[x] % F for x in G}
    for x in marks:
        used = forbidden | {t for t, _, _ in requests}
        for alpha in range(F):
            labels = [(a * p[x] - alpha) * pow((beta - a) % F, -1, F) % F for a in nu]
            if len(set(labels)) == 3 and not set(labels) & used:
                break
        else:
            raise ArithmeticError("no intercept")
        scale = evaluate(Z, x, F)
        w[x] = (scale * alpha % F, scale * beta % F)
        requests.extend(request(j, t) for j, t in enumerate(labels))
    return w, requests


def check_family(build):
    w, requests = build()
    check(len(requests) == len({t for t, _, _ in requests}) == SIZE, "distinct challenges")
    data = []
    for t, lead, f in requests:
        mask = {x for x in G if (w[x][0] + t * w[x][1]) % F == f[x]}
        check(len(mask) == A, "full score")
        vand = [[pow(x, j, F) for j in range(K)] for x in G]
        check(rank([v[:-1] + [(f[x] - lead * v[-1]) % F]
                    for x, v in zip(G, vand)]) == K - 1, "leading coefficient")
        check(rank([v + [w[x][1]] for x, v in zip(G, vand) if x in mask]) == K + 1,
              "nonjoint")
        data.append((t, lead, locator(set(G) - mask, F)))

    def rows(step, omitted=None, augment=False):
        for idx, (t, lead, q) in enumerate(data):
            if idx == omitted:
                continue
            for shift in range(J + step + 1):
                v = [0] * shift + q + [0] * (J + step - shift)
                col = v + [t * c % F for c in v]
                if augment:
                    col.append(lead if shift == J + 1 else 0)
                yield col

    ranks = [rank(rows(step)) for step in (-1, 0, 1)]
    check(ranks == [N - 3, N + 1, N + 4], "three rank values")
    check(rank(rows(1, augment=True)) == ranks[2] + 1, "certificate exists")
    for i in range(SIZE):
        check(rank(rows(1, i, True)) == rank(rows(1, i)), "no certificate after deletion")
    print(f"{build.__name__} passed with ranks {ranks}, {SIZE} labels and {SIZE} deletions")


def main():
    check(len(set(G)) == N, "grid size")
    for build in (two_classes, three_classes):
        check_family(build)
    n = 2**30
    k = n // 2
    for j in (16779667, 16779668):
        h = k - 2*j + 2
        cap = 2*h - 3
        check((h - 2) * (comb(2*h + 4, 8) + comb(n, 2)) < BLS, "field room")
        check(cap == n + 1 - 4*j == 4*(n//4 - j + 1) - 3, "both cardinalities")
        print(f"BLS arithmetic passed for score {k+j} and support {cap}")


if __name__ == "__main__":
    main()
