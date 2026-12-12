#!/usr/bin/env python3
"""Exact resultant certificates for the two centered Paley expansions."""

from math import comb, isqrt, prod

from probe_paley_shift_multiplicities import require


def obstruction(j, r):
    """Coefficients in ascending powers of the smaller size minus one."""
    f = [(j-1)*(r+1), -(j-1)*r, 2*r]
    for i in range(2, j+1):
        f = [a*i+b for a, b in zip(f+[0], [0]+f)]
    f = [a*r**(j-2) for a in f]
    f[2] -= (j+1)*prod(i*r+1 for i in range(2, j+1))
    return f


def dual(j, r):
    f = obstruction(j, r)
    return [a*(-r-1)**i*r**(j+1-i) for i, a in enumerate(f)][::-1]


def resultant(f, g):
    """Sylvester determinant by fraction-free Gaussian elimination."""
    def rows(a, k):
        return [[0]*i + a[::-1] + [0]*(k-i-1) for i in range(k)]
    mat = rows(f, len(g)-1) + rows(g, len(f)-1)
    sign = prev = 1
    for j in range(len(mat)-1):
        if mat[j][j] == 0:
            i = next((i for i in range(j+1, len(mat)) if mat[i][j]), None)
            if i is None:
                return 0
            mat[i], mat[j] = mat[j], mat[i]
            sign *= -1
        pivot = mat[j][j]
        for i in range(j+1, len(mat)):
            for k in range(j+1, len(mat)):
                num = pivot*mat[i][k] - mat[i][j]*mat[j][k]
                mat[i][k], rem = divmod(num, prev)
                require(rem == 0, ("inexact division", i, j, k))
        prev = pivot
    return sign*mat[-1][-1]


def reduced(j, r):
    factor = r**(4*j)*(r+1)**(j+6)*(3*r+1)**(2 if j == 3 else 1)
    value, rem = divmod(resultant(obstruction(3, r), dual(j, r)), factor)
    require(rem == 0, ("normalization", j, r))
    return -value if j == 5 else value


def forward(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out


def verify_all_orders():
    for j, degree in ((3, 9), (4, 15), (5, 20)):
        # The raw resultant has degree at most 10j+2 in r.
        values = [reduced(j, r) for r in range(100, 100+10*j+3)]
        diff = forward(values)
        require(not any(diff[degree+1:]), ("degree", j))
        require(all(c > 0 for c in diff[:degree+1]), ("positive", j))
        early = [reduced(j, r) for r in range(2, 100)]
        require(all(early), ("small order", j))
        require(all(sum(c*comb(100-r+i-1, i)*(-1)**i for i, c in enumerate(diff[:degree+1]))
                    == value for r, value in enumerate(early, start=2)), ("interpolation", j))
        require(max(max(map(abs, early)), sum(diff)) < 10**{3: 24, 4: 40, 5: 56}[j],
                ("coefficient bound", j))
        print(f"j={j}, degree {degree}, positive coefficients at 100, "
              f"largest small value {max(map(abs, early))}, sum {sum(diff)}")


def small_cases():
    # K2 can vanish at eligible sizes only for this tuple.
    cases = []
    for m in (3, 4):
        for n in range(m, 7):
            for r in range(2, 10):
                p = r*m*n+r+1
                if (2*r*(m+n) - (r+3)) % p == 0:
                    cases.append((r, m, n, p))
    require(cases == [(4, 3, 3, 41)], cases)

    # In the quadratic case check the primitive dual polynomials independently.
    C = [-9, -6, 12, 2]
    possible = set()
    for j in (3, 4, 5):
        t = abs(resultant(C, dual(j, 2)))
        require(t > 0, ("zero resultant", j))
        i = 2
        while i*i <= t:
            while t % i == 0:
                possible.add(i)
                t //= i
            i += 1
        if t > 1:
            possible.add(t)
    primes = sorted(p for p in possible if p > 7)
    require(primes == [31, 59, 73, 17911, 194179], primes)
    survivors = []
    for p in primes:
        d = (p-3)//2
        for m in range(3, isqrt(d)+1):
            if d % m == 0 and sum(c*m**i for i, c in enumerate(C)) % p == 0:
                survivors.append((p, m, d//m))
    require(survivors == [(73, 5, 7)], survivors)
    print(f"Quadratic candidate primes {primes}, surviving sizes {survivors}.")


def examples():
    for p, r, U, V in [(41, 4, (1, 12, 13), (2, 5, 38)),
                       (73, 2, (1, 31, 40, 45, 53), (2, 3, 20, 28, 47, 55, 72))]:
        d = (p-1)//r
        require(len(U)*len(V) == d-1, ("equality", p))
        require(all(pow(1-u*v, d, p) == 1 for u in U for v in V), ("shifted", p))
        A = [pow(u, -1, p) for u in U]
        B = [0, *V]
        require(all(pow(v-a, d, p) == pow(-a, d, p) for a in A for v in B),
                ("projective", p))
        print(f"p={p}, order {r}: verified {len(U)} by {len(V)} shifted product.")


if __name__ == "__main__":
    verify_all_orders()
    small_cases()
    examples()
