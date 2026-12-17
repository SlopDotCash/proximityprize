"""Square-root obstruction in jet-pole-resonances.md. Exact Laurent-log tests."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: jet_pole_resonances_rank.py")

from fractions import Fraction as F
from math import factorial


class P(dict):
    """Laurent polynomials with key (T power, log T power)."""

    def __add__(s, b):
        r = P(s)
        for k, v in co(b).items():
            r[k] = r.get(k, 0) + v
        return P({k: v for k, v in r.items() if v})

    __radd__ = __add__

    def __mul__(s, b):
        r = P()
        for (i, j), v in s.items():
            for (h, k), w in co(b).items():
                r[i + h, j + k] = r.get((i + h, j + k), 0) + v * w
        return P({k: v for k, v in r.items() if v})

    __rmul__ = __mul__

    def __neg__(s):
        return s * (-1)

    def __sub__(s, b):
        return s + -b

    def __rsub__(s, b):
        return -s + b

    def __pow__(s, i):
        return s * s ** (i - 1) if i else co(1)

    def __truediv__(s, b):
        return s * F(1, b)

    def val(s, t, l):
        return sum((v * t**i * l**j for (i, j), v in s.items()), F(0))

    def int(s, divide=False):
        r = P()
        for (i, j), v in (s if divide else s * Y).items():
            if not i:
                r += P({(0, j + 1): v / (j + 1)})
            else:
                for k in range(j + 1):
                    r += P(
                        {
                            (i, j - k): v
                            * factorial(j)
                            * (-1) ** k
                            / factorial(j - k)
                            / i ** (k + 1)
                        }
                    )
        return r


def co(c):
    return c if isinstance(c, P) else P({(0, 0): F(c)})


T = P({(1, 0): F(1)})
I = P({(-1, 0): F(1)})
Y = (T - I) / 2
t = (T + I) / 2
Q = Y * Y
S = 2 * t
V = Y.int()
U = V.int()


def rank(rows):
    rows = [r[:] for r in rows]
    piv = []
    det = 1
    for c in range(len(rows[0])):
        k = len(piv)
        for j in range(k, len(rows)):
            if rows[j][c]:
                break
        else:
            continue
        rows[k], rows[j] = rows[j], rows[k]
        p = rows[k][c]
        piv.append(c)
        det *= p
        rows[k] = [z / p for z in rows[k]]
        for i in range(len(rows)):
            if i != k:
                rows[i] = [z - rows[i][c] * w for z, w in zip(rows[i], rows[k])]
    return len(piv), rows[: len(piv)], det


def deriv(p):
    # T d/dT = Y d/dt.
    q = P()
    for (i, j), v in co(p).items():
        if i:
            q += P({(i, j): v * i})
        if j:
            q += P({(i, j - 1): v * j})
    return q


def im(row, x, L):
    R, A, B, f, g, Rv = row
    # None in the R column denotes S^2/Y, whose primitive uses S^2 dT/T.
    div = R is None
    R = S * S if div else co(R)
    q1 = R.int(div)
    q = q1.int()
    assert deriv(q1) == (R if div else Y * R) and deriv(q) == Y * q1
    assert all(j <= 1 and abs(i) < 30 for poly in (q, q1, R) for i, j in poly)

    def z(w):
        return co(w).val(x, L)

    y = z(Y)
    i = z(Q)
    d = z(S)
    t0 = z(t)

    def der(w):
        return z(deriv(w)) / y

    def der2(w):
        return z(deriv(deriv(w))) / i - der(w) * t0 / i

    r, j, w, rp = z(R), z(q1), z(q), der(R)
    if div:
        r = d * d / y
        rp = 4 * d / y - d * d * t0 / y**3
        a = 2 * d / y
        ap = 4 / y - 2 * d * t0 / y**3
        app = -8 * t0 / y**3 + 2 * d * (2 * t0 * t0 + 1) / y**5
        b0 = -d * d / (2 * y**3)
    else:
        a = z(A)
        ap = der(A)
        app = der2(A)
        b0 = (
            z(B)
            if isinstance(B, (P, int))
            else {None: t0 / y, "ys2": 2 * t0 * t0 / y, "Y": 1 / (2 * y)}[B]
        )
    l = t0 / i
    C = -1 / (12 * i**2)
    b = l / 2
    dl = (j - w * d / i) / (2 * i)
    dlp = (r - 2 * j * d / i - 2 * w / i + 2 * w * (d / i) ** 2) / (2 * i)
    dlpp = (
        rp
        - 3 * r * d / i
        - 6 * j / i
        + 6 * j * (d / i) ** 2
        + 12 * w * d / i**2
        - 6 * w * (d / i) ** 3
    ) / (2 * i)
    db = (2 * dl - a - z(f)) / 4
    dbpp = (2 * dlpp - app - der2(f)) / 4
    dc = (dlp + 2 * l * dl - a * l - b0 - 2 * der(f) - 2 * l * z(f) - z(g)) / 12
    de = (
        -der2(f)
        - 2 * l * der(f)
        - z(f) * 12 * C
        - 2 * der(g)
        - 2 * l * z(g)
        - z(Rv) / (2 * y)
    ) / 24
    return 24 * (dc - l * db / 2 - (2 * dlp - ap - der(f)) / 8), 24 * (
        de - db * C - b * dc + b * b * db - dbpp / 6
    )


# Each tuple is r, r_S, r_Q, p_V, p_U, r_V. None in r_Q denotes t/Y.
# The r_Q labels "Y" and "ys2" encode 1/(2Y) and S²/(2Y).
cols = {
    1: [(Y, 0, "Y", 0, 0, 0), (None, 0, 0, 0, 0, 0)],
    2: [(V, 0, 0, 0, 0, 1), (Y * S, Y, None, 0, 0, 0)],
    3: [
        (V * S, V, 0, 0, 0, S),
        (Y**3, 0, 3 * Y / 2, 0, 0, 0),
        (0, 0, 0, V, 0, 0),
        (Y * S * S, 2 * Y * S, "ys2", 0, 0, 0),
    ],
    4: [
        (U * S, U, 0, 0, 0, 0),
        (V * Q, 0, V, 0, 0, Q),
        (0, 0, 0, U, V, 0),
        (V * S * S, 2 * V * S, 0, 0, 0, S * S),
        (S * Y**3, Y**3, 3 * t * Y, 0, 0, 0),
    ],
    5: [
        (U * Q, 0, U, 0, 0, 0),
        (Y**5, 0, 5 * Y**3 / 2, 0, 0, 0),
        (0, 0, 0, 0, U, 0),
        (U * S * S, 2 * U * S, 0, 0, 0, 0),
        (V * Q * S, V * Q, V * S, 0, 0, Q * S),
    ],
    6: [
        (V * Q**2, 0, 2 * V * Q, 0, 0, Q**2),
        (U * Q * S, U * Q, U * S, 0, 0, 0),
        (Y**5 * S, Y**5, 5 * t * Y**3, 0, 0, 0),
    ],
    7: [(U * Q**2, 0, 2 * U * Q, 0, 0, 0), (Y**7, 0, 7 * Y**5 / 2, 0, 0, 0)],
}
if not __debug__:
    raise RuntimeError("Enable assertions")
assert deriv(V) == Y**2 and deriv(U) == V * Y
for k, G in cols.items():
    rows = []
    for x in map(F, [2, 3, 4]):
        for i in [0, 1]:
            rows.extend(
                [
                    [im(row, x, F(1))[i] - im(row, x, F(0))[i] for row in G],
                    [im(row, x, F(0))[i] - im(row, 1 / x, F(0))[i] for row in G],
                ]
            )
    assert all(0 < x.denominator < 10**75 for row in rows for x in row)
    n, _, p = rank(rows)
    assert n == (2, 2, 4, 5, 5, 3, 2)[k - 1]
    assert n == len(G) and 0 < abs(p.numerator) < 10**75 and p.denominator < 10**75
    print("order", k, "rank", n, "pivot product", p)
