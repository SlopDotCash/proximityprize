"""Exact symbolic branch comparisons and population bounds for movable-branches.md."""

if __name__ == "__main__:
    import sys as _sys
    if len(_sys.argv) > 1:
            _sys.exit("usage: movable_branches.py")

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil, comb, factorial, prod

MAX_U = 10_000_000
prime = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def norm(z):
    return z if isinstance(z, Poly) else Poly({(0, ()): F(z)})


class Poly:
    # Monomials are K^i times products of symbol names. K is invertible.
    def __init__(self, a):
        self.c = {m: b for m, b in a.items() if b}

    def __repr__(self):
        return str(self.c)

    def __bool__(self):
        return bool(self.c)

    def __neg__(self):
        return Poly({m: -a for m, a in self.c.items()})

    def __add__(self, z):
        t = defaultdict(F, self.c)
        for m, b in norm(z).c.items():
            t[m] += b
        return Poly(t)

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return z + (-self)

    def __mul__(self, z):
        t = defaultdict(F)
        for (i, m), a in self.c.items():
            for (j, n), b in norm(z).c.items():
                t[i + j, tuple(sorted(m + n))] += a * b
        return Poly(t)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * (F(1) / n)

    def __pow__(self, n):
        assert n >= 0
        return prod([self] * n, start=one)

    def sub(self, rep):
        return sum(
            (
                Poly({(i, ()): a}) * prod(rep(s) for s in m)
                for (i, m), a in self.c.items()
            ),
            zero,
        )

    def diff(self, d):
        out = zero
        for (i, m), a in self.c.items():
            if i:
                out += Poly({(i - 1, m): a * i}) * var("K" + d)
            for j, s in enumerate(m):
                if s in ("v", "h"):
                    dz = int(s == d)
                else:
                    dz = var(s + d)
                out += Poly({(i, m[:j] + m[j + 1 :]): a}) * dz
        return out

    def test(self, b):
        assert not self - b, self - b


one, zero = norm(1), norm(0)
K, ki = Poly({(1, ()): F(1)}), Poly({(-1, ()): F(1)})
coords = "xyvh"


@lru_cache(None)
def var(s):
    if s == "K":
        return K
    if s[0] == "K" and "h" in s:
        return zero
    s = s[0] + "".join(sorted(s[1:], key=coords.index))
    return Poly({(0, (s,)): F(1)})


v, h, phi, Q, T = map(var, "vhPQT")


def D(z):
    return z.diff("x") + v * z.diff("y") + h * z.diff("v") + phi * z.diff("h")


L = ki * K.diff("v")
a = ki * D(K)


def coef(A, i):
    return A.get(i, zero)


def conv(A, B, n):
    return sum((z * B[n - i] for i, z in A.items() if n - i in B), zero)


def times(A, B, n):
    return {j: conv(A, B, j) for j in range(n + 1)}


def power(A, m, n):
    # generalized binomial powers of a series with constant 1
    coef(A, 0).test(one)
    t = {i: z for i, z in A.items() if i}
    result = {0: one}
    x = {0: one}
    b = F(1)
    for i in range(1, n + 1):
        b *= F(m - i + 1, i)
        if not b:
            break
        x = times(x, t, n)
        for j in range(i, n + 1):
            result[j] = coef(result, j) + b * x[j]
    return result


def taylor(sym, delta, n, e, linear=False):
    # Taylor expansion at (a,y,v,h), all coefficient derivatives independent.
    res = zero
    for j in range(1, n + 1):
        for t in combinations_with_replacement(coords, j):
            if sum(1 if q == "h" else e for q in t) > n:
                continue
            if linear and t.count("h") > int(sym in "PQ"):
                continue
            s = var(sym + "".join(t))
            if not s:
                continue
            z = {0: one}
            for i in t[:-1]:
                z = times(z, delta[i], n)
            res += (
                conv(z, delta[t[-1]], n)
                * s
                / prod(factorial(t.count(i)) for i in coords)
            )
    return res


def solve(m, through, mode):
    # u = K*z^sig * U, z=t^(1/e), R=K^M/M,
    # u' = R*u^(1-M) + Q*u + T + S/u + V*u^2 (last terms only in preliminary tests).
    e = abs(m + 1)
    sig = 1 if m > 0 else -1
    lam = F(1, m + 1)
    Delta = {i: {} for i in coords}
    ph = {0: phi}
    k = {0: one}
    q = {0: Q}
    tt = {0: T}
    ss = {0: var("S")}
    vv = {0: var("V")}
    U = {0: one}

    def s(j):
        return coef(ph, j) + (0 if mode == "flow" else K * coef(U, j - sig))

    for n in range(1, through + 1):
        Delta["x"][n] = one * int(n == e)
        Delta["y"][n] = F(e, n) * (v if n == e else coef(Delta["v"], n - e))
        Delta["v"][n] = F(e, n) * (h if n == e else coef(Delta["h"], n - e))
        Delta["h"][n] = F(e, n) * s(n - e)
        restricted = m < 0 and mode in ("flow", "final")
        ph[n] = taylor("P", Delta, n, e, restricted)
        if mode == "flow":
            continue
        k[n] = ki * taylor("K", Delta, n, e)
        q[n] = taylor("Q", Delta, n, e, restricted)
        # coefficient n of the rescaled exact ODE, leaving U_n on the left
        rhs = lam * conv(power(k, m + 1, n), power(U, -m, n), n) + conv(q, U, n - e)
        if mode == "constant" or m < 0:
            tt[n] = taylor("T", Delta, n, e, restricted)
            rhs += ki * coef(tt, n - e + sig)
        if mode == "simple_part":
            ss[n] = taylor("S", Delta, n, e)
            rhs += ki**2 * conv(ss, power(U, -1, n), n - e + 2 * sig)
        if mode == "quadratic":
            vv[n] = taylor("V", Delta, n, e)
            rhs += K * conv(vv, power(U, 2, n), n - e - sig)
        U[n] = rhs / (1 + F(n, e))
    return {i: s(i) for i in range(min(sig, 0), through + min(sig, 0) + 1)}


def jets(m):
    lam = F(1, m + 1)
    M = m + 1
    e = abs(M)
    p1 = (1 + lam) / (4 + lam)
    p2 = p1 * (2 + lam) / (5 + lam)
    U = (a + Q) / 2
    B = U + var("Ph") / (1 + lam)
    E = (
        L / ((1 + lam) * (2 + lam))
        + var("Qh") / (1 + lam)
        + (T * ki**2 if m < 0 else 0)
    ) / (3 + lam) + var("Phh") / (2 * (1 + lam) ** 2)
    W = (D(a) / 2 + M * a * a / 2 + D(Q) + M * Q * U) / 3 - (M - 1) * U**2 / 2
    C = (
        W
        + var("Ph") * B / (2 + lam)
        + D(var("Ph")) / (1 + lam)
        + var("Pv") / ((1 + lam) * (2 + lam))
    )
    if m > 0:
        flow = solve(m, 2 * e, "flow")
        (solve(m, e, "constant")[e] - flow[e]).test(T / (2 - lam))
        if m == 2:
            (solve(m, 2, "simple_part")[2] - flow[2]).test(var("S") * ki / (1 + lam))
        else:
            (solve(m, 2 * e, "quadratic")[2 * e] - flow[2 * e]).test(
                var("V") * K**2 / (3 - lam)
            )
    for mode in ["early", "final"] if m < 0 else ["final"]:
        n = 2 * e + (2 if m > 0 else (-1 if mode == "final" else -2))
        series = solve(m, n + int(m < 0), mode)
        # Infinity with unconstrained phi_hh has the same flow up to t^1.
        flow = solve(m, n + int(m < 0), "flow")
        expected = {
            int(e * lam): K,
            int(e * (1 + lam)): K * B,
            int(e * (2 + lam)): K * C,
            int(e * (2 + 2 * lam)): K**2 * E,
        }
        for i, val in series.items():
            right = coef(expected, i)
            if m < 0 and mode == "final":
                right = right.sub(
                    lambda s: zero if s[0] in "PQ" and s.count("h") >= 2 else var(s)
                )
            (val - flow[i]).test(right)
    if m < 0:
        # Test precisely the three potentially missed terms before any restrictions.
        extra = (
            F(4, 3) * K**3 * var("Phhh")
            + F(2, 3) * K**3 * var("Qhh")
            + F(2, 3) * K * var("Th")
        )
        (solve(m, 4, "early")[3] - solve(m, 4, "flow")[3]).test(K * C + extra)
    print("all moving Taylor coefficients and gaps pass for m", m)
    # Derive E from the product of the two variations, and reduce B_h.
    P = (1 + lam) * (2 + lam) * (3 + lam)
    target = (
        (ki * K.diff("v") / P) * (3 + 2 * lam) * (4 + 2 * lam) / ((1 + lam) * (2 + lam))
    )
    bh = B.diff("h") - L / (2 * p1)
    eh = E - target
    # Solve the two constraints over the rationals with L a free input.
    phh = (0, ("Phh",))
    qh = (0, ("Qh",))
    lv = (-1, ("Kv",))
    tk = (-2, ("T",))

    def row(z):
        if m < 0:
            return (z.c.get(qh, 0), z.c.get(tk, 0), -z.c.get(lv, 0))
        return (z.c.get(qh, 0), z.c.get(phh, 0), -z.c.get(lv, 0))

    i, j, d = row(bh)
    l, r, b = row(eh)
    det = i * r - j * l
    J = (d * r - j * b) / det
    Z = (i * b - d * l) / det
    H = Z if m > 0 else F(0)
    if m < 0:
        assert Z == F(-8, 3)

    def reduce(s):
        if s == "T" and m < 0:
            return Z * L * K**2
        if s[0] == "P" and s.count("h") >= 2:
            z = H * L
            ind = s[1:-2]
        elif s[0] == "Q" and "h" in s:
            z = J * L
            ind = s[1:-1]
        else:
            return var(s)
        for u in ind:
            z = z.diff(u)
        return z

    bh.sub(reduce).test(0)
    eh.sub(reduce).test(0)
    relation = p2 * C.diff("h") - p1 * (B.diff("v") + L * B) / 2 - L * var("Ph") / 6
    z = relation.diff("h").sub(reduce)
    X = z.c[-1, ("Kvv",)]
    Y = z.c[-2, ("Kv", "Kv")] + X
    z.test(X * L.diff("v") + Y * L**2)
    order = X / (lam * Y)
    for i in range(-500, 501):
        assert 0 < abs(order.numerator - i * order.denominator) < prime

    # Entire linear system, including its right sides
    def descend(s):
        if s[0] == "K" and "v" in s:
            return zero
        if (s[0] == "Q" and "h" in s) or (s[0] == "P" and s.count("h") >= 2):
            return zero
        return var(s)

    ky = ki * K.diff("y")
    B.diff("v").sub(descend).test((ky + var("Qv")) / 2 + var("Pvh") / (1 + lam))
    C.diff("h").sub(descend).test(
        ky / 6 + var("Qv") / 3 + (3 + lam) * var("Pvh") / ((1 + lam) * (2 + lam))
    )
    det2 = (5 + lam) / (6 * (1 + lam) * (2 + lam))
    assert det2 == (3 + lam) / (2 * (1 + lam) * (2 + lam)) - 1 / (3 * (1 + lam))
    assert max(4 + 3 * m, -3 * m) < 11
    assert det and det2 and X and Y
    for z in (det, H, J, Z, X, Y, lam, order, det2):
        assert abs(z.numerator) < prime and z.denominator < prime
    print("m, H, J, X, Y, excluded multiplicity:", m, H, J, X, Y, order)


def normalized():
    B, C, E, F4 = map(var, "ABCD")
    g = [one]
    for i in range(1, 5):
        g.append((g[-1].diff("x") - B * g[-1]) / i)
    b = [one, B, C, E, F4]
    _, I1, I2, I3, I4 = [
        sum((b[i] * g[n - i] for i in range(n + 1)), zero) for n in range(5)
    ]
    I1.test(0)
    I2.test(C - (B**2 + B.diff("x")) / 2)
    I3.test(E - B * C + B**3 / 3 - B.diff("x").diff("x") / 6)
    J4 = I4 + I2**2 / 2 - I3.diff("x") / 2 + I2.diff("x").diff("x") / 12
    J4.test(
        F4
        - B * E
        + C**2 / 2
        + (B * C.diff("x") - C * B.diff("x") - E.diff("x")) / 2
        + (C.diff("x").diff("x") + 2 * B.diff("x") ** 2 - B * B.diff("x").diff("x"))
        / 12
    )
    print("normalized operator, I2, I3, J4 pass")


def determinant(A):
    # Leibniz formula via first-row expansion, only matrices of order <= 4.
    if not A:
        return 1
    return sum(
        (-1) ** j * c * determinant([r[:j] + r[j + 1 :] for r in A[1:]])
        for j, c in enumerate(A[0])
    )


@lru_cache(None)
def rising(a, j):
    return prod(a + i for i in range(j))


def hankel():
    count = 0
    for b in range(1, 5):
        A = [[comb(32 + i + l + b - 1, b - 1) for l in range(b)] for i in range(b)]
        assert determinant(A) == (-1) ** (b * (b - 1) // 2)
    for e in (2, 3):
        for j in (2, 3, 4):
            r = 2 * min(j, 3) * MAX_U
            assert 32 + 2 * r - 2 <= 120000030
            for a0 in range(-e * j + 1, 10 * e):
                if a0 % e == 0:
                    continue
                beta = F(a0, e)
                for b in range(j + 1):
                    if b and -b >= beta:
                        continue
                    x, y = 32 - beta, F(33 + 2 * b)
                    for val in (-beta, 1 + beta, x, y - x):
                        assert (
                            val.denominator == e
                            and max(abs(e * val), abs(e * (val + 2 * r + 42)))
                            < 10**9
                            < prime
                        )
                    assert y + 2 * r < prime
                    c = (
                        rising(-beta, 32)
                        * rising(1 + beta, 2 * b)
                        / factorial(32 + 2 * b)
                    )
                    assert c
                    moments = []
                    for k in range(7):
                        got = sum(
                            (-1) ** i
                            * comb(2 * b, i)
                            * rising(-beta, 32 + k + i)
                            / factorial(32 + k + i)
                            for i in range(2 * b + 1)
                        )
                        assert got == c * rising(x, k) / rising(y, k)
                        moments.append(got)
                    A = [moments[i : i + 4] for i in range(4)]
                    predicted = c**4 * prod(
                        factorial(i)
                        * rising(x, i)
                        * rising(y - x, i)
                        / rising(y, 3 + i)
                        for i in range(4)
                    )
                    assert predicted and determinant(A) == predicted
                    count += 1
    print(
        "integer blocks 1..4 and",
        count,
        "fractional block cases pass, production factor ranges pass",
    )


def accounting():
    k = 2**29
    A = 722375000
    U = 2600000
    assert 0 < U <= MAX_U < A - k + 1
    assert prime > max(k + 3, 31275506287 + 4, 27, 32 * MAX_U + 200)
    assert F(100, 3) - 4 > 10
    prices = []
    for d in range(24, 28):
        T = (d * 8**4 + 11 * (4 * (d - 1) * 8**3 - F(25, 12) * 8**4)) / 24
        assert T > 0
        for j in (2, 3, 4):
            h = min(j, 3) * U
            r = 2 * h
            level = r * (r - 1 + 32 + j)
            assert 2 * min(j, 3) > j
            assert level == (4 * min(j, 3) * U + 2 * j + 62) * (r - h)
            assert level <= (12 * U + 70) * (r - h)
        prices.append(ceil(T * (k + 4) ** 3 * (12 * U + 70)))
    assert max(prices) == 121192953874845437616067045554827673600
    print("worst high-contact ceiling:", max(prices))
    return prices


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    normalized()
    for m in (1, 2, -3):
        jets(m)
    hankel()
    accounting()
