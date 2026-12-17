"""Recover a projection from actual certificates, then restrict it to smaller fibers."""
from probe_mca_minimal_certificates import (F, G, J, K, N, rank, three_classes, two_classes)
from probe_padded_deep_mca import check, evaluate, locator


def solve(columns, rhs):
    """One solution of a rectangular system with dependent columns allowed."""
    mat = [list(r)+[b] for r, b in zip(zip(*columns), rhs, strict=True)]
    pivots = []
    for j in range(len(columns)):
        a = len(pivots)
        i = next((i for i in range(a, len(mat)) if mat[i][j]), None)
        if i is None:
            continue
        mat[i], mat[a] = mat[a], mat[i]
        c = pow(mat[a][j], -1, F)
        mat[a] = [x*c % F for x in mat[a]]
        for i, row in enumerate(mat):
            if i != a and row[j]:
                mat[i] = [(x-row[j]*y) % F for x, y in zip(row, mat[a])]
        pivots.append(j)
    check(all(not any(row) for row in mat[len(pivots):]), "inconsistent equations")
    result = [0]*len(columns)
    for i, j in enumerate(pivots):
        result[j] = mat[i][-1]
    return result


def interpolate(data):
    """Coefficients in increasing degree."""
    p = [0]*len(data)
    for x, y in data.items():
        v = locator((z for z in data if z != x), F)
        scale = y*pow(evaluate(v, x, F), -1, F) % F
        p = [(b+scale*a) % F for a, b in zip(v, p)]
    return p


def verify(p, dim):
    check(rank(p.values()) == dim, "projection rank")
    for j in range(dim):
        coeff = [sum(pow(x, j, F)*p[x][a] for x in G) % F for a in range(dim)]
        check(coeff == [int(a == j) for a in range(dim)], "reproduction")
    for col in p.values():
        check(all((sum(evaluate(col, x, F)*p[x][j] for x in G)-col[j]) % F == 0
                  for j in range(dim)), "idempotence")


def restrict(p, d, reciprocal=False):
    def scale(x):
        return pow(x, (d//2)*(K//d-1), F) if reciprocal else 1

    def phi(x):
        if not reciprocal:
            return pow(x, d, F)
        return (pow(x, d//2, F)+pow(G[1]*pow(x, -1, F), d//2, F)) % F

    small = {}
    for x in G:
        data = {y: evaluate(p[x], y, F)*scale(x)*pow(scale(y), -1, F) % F
                for y in G if y != x and phi(x) == phi(y)}
        check(len(data) == d-1, "complete fiber")
        small[x] = interpolate(data)
    verify(small, d-1)
    return small


def run(build):
    w, requests = build()
    terms, columns = [], []
    for t, lead, f in requests:
        misses = [x for x in G if (w[x][0]+t*w[x][1]-f[x]) % F]
        q = locator(misses, F)
        coeff = interpolate({x: f[x] for x in G[:K]})
        for s in range(J+2):
            v = [0]*s + q + [0]*(J+1-s)
            terms.append((v, coeff))
            columns.append(v+[t*x % F for x in v]+[lead if s == J+1 else 0])
    weights = solve(columns, [0]*(len(columns[0])-1)+[1])
    kernel = [[sum(c*q[i]*f[j] for c, (q, f) in zip(weights, terms)) % F
               for j in range(K)] for i in range(N-K+2)]
    diagonal = [0]*(N+1)
    for i, row in enumerate(kernel):
        for j, a in enumerate(row):
            diagonal[i+j] = (diagonal[i+j]+a) % F
    check(diagonal == locator(G, F), "diagonal")
    p = {}
    recovered = [[0]*K for _ in range(N)]
    for x in G:
        section = [evaluate(list(col), x, F) for col in zip(*kernel)]
        weight = pow(N*pow(x, N-1, F), -1, F)
        v = [0]*(K-1)
        for j in reversed(range(K-1)):
            v[j] = (weight*section[j+1]+(x*v[j+1] if j+1 < K-1 else 0)) % F
        check((weight*section[0]+x*v[0]) % F == 0, "removable root")
        p[x] = v
        for i, a in enumerate(locator((y for y in G if y != x), F)):
            for j, (b, c) in enumerate(zip([0]+v, v+[0])):
                recovered[i][j] = (recovered[i][j]+a*(b-x*c)) % F
    check(recovered == kernel+[[0]*K for _ in range(N-len(kernel))], "inverse formula")
    verify(p, K-1)
    # Take the weighted adjoint of the complementary projection. The
    # off-diagonal entries now come from the transposed polynomial.
    dual = {}
    for x in G:
        data = {y: (int(y == x) - x*pow(y, -1, F)*evaluate(p[y], x, F)) % F for y in G}
        col = interpolate(data)
        check(not any(col[N-K+1:]), "complementary degree")
        dual[x] = col[:N-K+1]
        for y in G:
            check(((y-x)*data[y]*N*pow(x, N-1, F)
                   - evaluate([evaluate(row, x, F) for row in kernel], y, F)) % F == 0,
                  "transpose")
    verify(dual, N-K+1)
    disp = [[(y-x)*evaluate(p[x], y, F) % F for x in G] for y in G]
    check(rank(disp) == rank(kernel), "displacement rank")
    for d in (2, 4, 8, 16):
        direct = restrict(p, d)
        restrict(p, d, True)
        for e in (2, 4, 8):
            if e < d:
                check(restrict(direct, e) == restrict(p, e), "successive restrictions")
        for z in G:
            if z != 1 and pow(z, d, F) == 1:
                trace = sum(evaluate(p[x], z*x % F, F) for x in G)
                check((trace+pow(z, -1, F)) % F == 0, "rotation trace")
    print(f"{build.__name__}: rank {rank(kernel)}, inverse, powers, reciprocal maps and traces passed")


if __name__ == "__main__":
    for family in (two_classes, three_classes):
        run(family)
    check(64*(16779667-2531+1) > 2*(2**29-2531+1), "physical rank lower bound")
