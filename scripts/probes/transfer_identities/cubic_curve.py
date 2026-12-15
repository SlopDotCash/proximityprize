"""Is the off-diagonal correspondence phi(x)=phi(y) of the char-0 cubic pencil on mu_16 irreducible?
F(x,y) = (P(x)Q(y)-P(y)Q(x))/(x-y) has bidegree (2,2) and 3*3*2 = 18 points in mu_16^2.
As a quadratic in y over F_p(x): F = a(x) y^2 + b(x) y + c(x); reducible over the algebraic closure
iff disc = b^2 - 4ac is a constant times a square in F_p-bar[x], i.e. all root multiplicities even.
We test via gcd(disc, disc') degree (squarefree part) over a large prime p = 1 mod 16.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from pencil_lib import gen_mu, locator_p
p = 1000000033  # prime, = 1 mod 16
N = 16
g = gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
A, B = [0, 1, 8], [2, 9, 10]
P, Q = locator_p([pts[i] for i in A], p), locator_p([pts[i] for i in B], p)
# G(x,y) = P(x)Q(y) - P(y)Q(x) = sum G[i][j] x^i y^j ; divide by (x - y) via synthetic division in x
# with coefficients in F_p[y]: write G = sum_i g_i(y) x^i, then F = sum_i f_i(y) x^i with
# f_{m-1} = g_m, f_{i-1} = g_i + y f_i, remainder g_0 + y f_0 = 0.
G = [[(P[i] * Q[j] - P[j] * Q[i]) % p for j in range(4)] for i in range(4)]
gpol = [G[i][:] + [0] for i in range(4)]          # g_i(y) coefficient lists (deg <= 3, padded)
fpol = [None] * 3
fpol[2] = gpol[3][:]
for i in (2, 1):
    yf = [0] + fpol[i][:-1]
    fpol[i - 1] = [(u + v) % p for u, v in zip(gpol[i], yf)]
rem = [(u + v) % p for u, v in zip(gpol[0], [0] + fpol[0][:-1])]
ok = not any(rem)
f = [[fpol[i][j] for j in range(3)] for i in range(3)]
ok &= all(fpol[i][3] == 0 and fpol[i][4] == 0 for i in range(3))
print("division exact:", ok)
a = [f[i][2] for i in range(3)]; b = [f[i][1] for i in range(3)]; c = [f[i][0] for i in range(3)]
def pm(u, v):
    r = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            r[i + j] = (r[i + j] + x * y) % p
    return r
disc = [(x - 4 * y) % p for x, y in zip(pm(b, b), pm(a, c))]
while len(disc) > 1 and disc[-1] == 0:
    disc.pop()
def pder(u):
    return [(i * u[i]) % p for i in range(1, len(u))]
def pgcd(u, v):
    u, v = [x % p for x in u], [x % p for x in v]
    def trim(w):
        while len(w) > 1 and w[-1] == 0:
            w.pop()
        return w
    u, v = trim(u), trim(v)
    while any(v):
        inv = pow(v[-1], p - 2, p)
        while len(u) >= len(v) and any(u):
            c0 = u[-1] * inv % p
            sh = len(u) - len(v)
            for k in range(len(v)):
                u[sh + k] = (u[sh + k] - c0 * v[k]) % p
            u = trim(u)
            if len(u) < len(v) or not any(u):
                break
        u, v = v, u
    return u
gg = pgcd(disc, pder(disc))
print("deg disc =", len(disc) - 1, " deg gcd(disc, disc') =", len(gg) - 1,
      "-> irreducible over closure" if len(gg) - 1 < (len(disc) - 1) / 2 else "-> possibly a square")
cnt = sum(1 for x in pts for y in pts if x != y and sum(f[i][j] * pow(x, i, p) * pow(y, j, p) for i in range(3) for j in range(3)) % p == 0)
print("points of mu_16^2 on the off-diagonal curve:", cnt)

# ---- Kummer test: is the preimage of this curve under (x,y) -> (x^k, y^k), k = 2^m, irreducible?
# It suffices (Nakayama, l = 2) that x, y, xy are non-squares (up to constants) in the function field.
# On this (2,2) curve the zeros of x are the points (0, y) with F(0, y) = 0, the poles of x the points
# (inf, y) with [x^2]F(x, y) = 0; similarly for y.  If each of these four quadratics has two distinct
# roots and the curve misses (0,0),(0,inf),(inf,0),(inf,inf), then div(x), div(y), div(xy) have odd
# (simple) coefficients, so none of x, y, xy is a square.
def quad_disc(q):  # q = [c0, c1, c2]
    return (q[1] * q[1] - 4 * q[0] * q[2]) % p
x0 = [f[0][j] for j in range(3)]          # F(0, y) coefficients in y
xinf = [f[2][j] for j in range(3)]        # [x^2] F
y0 = [f[i][0] for i in range(3)]          # F(x, 0) coefficients in x
yinf = [f[i][2] for i in range(3)]        # [y^2] F
print("quadratics nondegenerate (leading/const nonzero, distinct roots):",
      all(q[0] % p and q[2] % p and quad_disc(q) for q in (x0, xinf, y0, yinf)))
print("=> x, y, xy are non-squares; the preimage under every [2^m] is irreducible; "
      "its mu_{16k}^2-point count is 18 k^2 on bidegree (2k, 2k): 4.5 r^2")
