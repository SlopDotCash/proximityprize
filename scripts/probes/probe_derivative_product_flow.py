#!/usr/bin/env python3
"""Exact symbolic replay of DerivativeProductFlow.lean (not a threshold proof).

Requires sympy. No floating point, field-size extrapolation, or numerical rank
assumptions. Polynomial support and trajectory checks are independent of Lean.
"""
from itertools import product
import sympy as s

x, u0, u1, u2, u3, r, b, c, z = variables = s.symbols("x u0 u1 u2 u3 r b c z")
PSI = (0, 0, 0, 0, 0, 3, 1, 2, 0)
U = (1, 1, 3, 2, 2, 3)
SHIFT = (0, 0, 1, 1, 1, 2)
BASE = (
    (0, 1, 1, 1, 1, 0, 0, 0, 1),
    (0, 1, 1, 1, 1, 0, 0, 0, 0),
    (0, 0, 1, 2, 3, 0, 0, 0, 0),
    (0, 1, 2, 2, 2, 0, 0, 0, 0),
    (0, 0, 0, 1, 2, 0, 0, 0, 0),
    (0, 0, 0, 2, 3, 0, 0, 0, 0),
)


def zero(expr):
    assert s.cancel(expr) == 0, expr


def base_d(p):
    return s.diff(p, x) + u1*s.diff(p, u0) + u2*s.diff(p, u1) + u3*s.diff(p, u2)


def system(m):
    sep = s.diff(m, u3)
    f, k, ell = [s.diff(m, u3, j) for j in (2, 3, 4)]
    n = base_d(m)
    j0, j1 = base_d(n), 2*base_d(sep) + s.diff(m, u2)
    vr = -j0-r*j1-r*b
    vb = -n*base_d(f)-n*c-f*j0-b*j1-b*b
    vc = -n*base_d(k)-n*r*ell-k*j0-c*j1-c*b

    def flow(p):
        return s.expand(sep*base_d(p)-n*s.diff(p, u3)
                        + vr*s.diff(p, r)+vb*s.diff(p, b)+vc*s.diff(p, c))

    g0, g1, g2 = n+sep*r, b-r*f, c-r*k
    zero(flow(g0)+g0*(base_d(sep)+s.diff(m, u2)+r*f)+sep*r*g1)
    zero(flow(g1)+g0*base_d(f)+n*g2+g1*(j1+b))
    zero(flow(g2)+g0*base_d(k)+g2*(j1+b))
    zero(s.diff(base_d(m), u3)-base_d(sep)-s.diff(m, u2))
    return sep, f, k, base_d(sep)+b, flow


def support(p):
    return s.Poly(p, *variables, domain=s.QQ).terms()


def degree(p, weights):
    return max((sum(a*w for a, w in zip(exp, weights))
                for exp, coeff in support(p) if coeff), default=0)


def grade_data(m):
    caps = tuple(max(degree(m, row), 4*u) for row, u in zip(BASE, U))
    weights = []
    for row, cap, u, shift in zip(BASE, caps, U, SHIFT):
        w = list(row)
        w[5:8] = (u+shift, cap+shift-u, cap+shift-2*u)
        weights.append(tuple(w))
    return caps, weights


def check(name, m, qbase, delta, depth):
    sep, f, k, td, flow = system(m)
    assert degree(m, PSI) == 0
    q = dict(zip(variables, qbase))
    q[b], q[c] = s.cancel(q[r]*f.subs(q, simultaneous=True)), s.cancel(q[r]*k.subs(q, simultaneous=True))
    zero(m.subs(q, simultaneous=True))
    for a, aa in ((x, 1), (u0, q[u1]), (u1, q[u2]), (u2, q[u3]), (u3, q[r]), (z, 0)):
        zero(delta(q[a])-aa)
    se = s.cancel(sep.subs(q, simultaneous=True))
    caps, weights = grade_data(m)
    p, target = r, q[r]
    populations = []
    for i in range(depth+1):
        zero(p.subs(q, simultaneous=True)-se**i*target)
        assert degree(p, PSI) <= i+3
        for cap, u, shift, w in zip(caps, U, SHIFT, weights):
            assert degree(p, w) <= u+shift+i*(cap+shift-u)
        populations.append(len(support(p)))
        if i < depth:
            p = s.expand(flow(p)-i*td*p)
            target = s.cancel(delta(target))
    print(f"{name}: depths 0..{depth}; support sizes {populations}; all 7 grades and derivative identities PASS")


def main():
    t = s.Symbol("t")
    # A rational differential-algebra solution of x+u3^4=0. All product
    # transitions are present. delta(x)=1, despite the nontrivial parameter.
    q = (-t**4, -s.Rational(64, 585)*t**13, s.Rational(16, 45)*t**9,
         -s.Rational(4, 5)*t**5, t, -1/(4*t**3), 0, 0, s.Integer(2))
    check("quartic rational trajectory", x+u3**4, q, lambda p: s.diff(p, t)/(-4*t**3), 12)

    # An ordinary polynomial solution with a nonconstant fourth derivative,
    # a scalar coordinate, mixed jet terms, and nonzero fourth partial of M.
    f = x**5/s.Integer(20)
    q = (x, f, s.diff(f, x), s.diff(f, x, 2), s.diff(f, x, 3), s.diff(f, x, 4), 0, 0, z)
    check("mixed polynomial trajectory", (u3-3*x**2)*(u3**3+u2+z+1), q, lambda p: s.diff(p, x), 3)
    check("singular polynomial trajectory", (u3-3*x**2)**2, q, lambda p: s.diff(p, x), 4)

    # Independent exact check of the three monomial constraints underlying
    # the universal Lean obstruction. This finite replay is not its proof.
    feasible = [(rr, bb, cc) for rr, bb, cc in product(range(9), repeat=3)
                if rr+bb <= rr+1 and cc <= bb+1 and rr <= cc+1 and 2*bb <= bb+1]
    assert (3, 1, 2) in feasible
    assert all(rr <= 3 and bb <= 1 and cc <= 2 for rr, bb, cc in feasible)
    print(f"uniform weights: {len(feasible)} feasible triples in [0,8]^3; sharp (3,1,2) PASS")
    print("No production threshold or geometric counting claim is made by this replay.")


if __name__ == "__main__":
    main()
