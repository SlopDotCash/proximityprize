#!/usr/bin/env python3
"""Exact symbolic checks for the graph elimination and actual normal forms.

Uses the frozen flow replay for the polynomial recurrence. Sympy supplies
independent rational substitutions and Groebner ideal membership checks.
This checks finite examples; universal statements are proved in Lean.
"""
import sympy as s
from probe_derivative_product_flow import (
    x,u0,u1,u2,u3,r,b,c,z,variables,base_d,system,zero,support,
)


def cleared(poly, sep, numerator, second, third, degree):
    out = 0
    replacements = (x,u0,u1,u2,u3,-numerator,-numerator*second,-numerator*third,z)
    for exponent, coefficient in support(poly):
        aux_degree = sum(exponent[5:8])
        assert aux_degree <= degree
        term = coefficient*sep**(degree-aux_degree)
        for a,e in zip(replacements,exponent):
            term *= a**e
        out += term
    return s.expand(out)


def check(name,m,depth):
    sep,f,k,ds,flow = system(m)
    numerator = base_d(m)
    assert sep != 0
    graph = {r:-numerator/sep,b:-numerator*f/sep,c:-numerator*k/sep}
    p,target = r,-numerator/sep
    sizes = []
    for i in range(depth+1):
        assert all(sum(e[5:8]) <= i+1 for e,a in support(p) if a)
        normal = cleared(p,sep,numerator,f,k,i+1)
        assert not normal.free_symbols.intersection({r,b,c})
        zero(normal-sep**(i+1)*p.subs(graph,simultaneous=True))
        zero(normal-sep**(2*i+1)*target)
        # A separate ideal reduction checks the original-ring congruence.
        if i <= 2:
            gb = s.groebner((numerator+sep*r,b-r*f,c-r*k),*variables,order='grevlex')
            zero(gb.reduce(s.expand(sep**(i+1)*p-normal))[1])
        sizes.append(len(s.Poly(normal,*variables).terms()))
        if i < depth:
            p = s.expand(flow(p)-i*ds*p)
            target = s.cancel(base_d(target)-numerator/sep*s.diff(target,u3))
    print(f"{name}: orders 0..{depth}, base normal-form populations {sizes}: PASS")


def boundaries():
    # No F or K nonvanishing is needed for the graph isomorphism.
    gb = s.groebner((2+3*r,b,c),r,b,c,domain=s.QQ)
    zero(gb.reduce(3*r+2)[1])
    zero(gb.reduce(b)[1]);zero(gb.reduce(c)[1])
    # Saturation is essential: I=(x*r,b,c) has an extra component at x=0.
    gb = s.groebner((x*r,b,c),x,r,b,c,domain=s.QQ)
    assert gb.reduce(r)[1] != 0
    zero(gb.reduce(x*r)[1])
    assert r.subs({x:0,r:1,b:0,c:0}) == 1
    # At S=N=0, R remains free: the regular-chart hypothesis cannot be omitted.
    gb = s.groebner((b,c),r,b,c,domain=s.QQ)
    assert gb.reduce(r)[1] == r
    # A terminal numerator can vanish identically on the regular graph.
    sep,f,k,ds,flow = system(u3+x)
    p1 = flow(r)
    assert cleared(p1,sep,base_d(u3+x),f,k,2) == 0
    print("Boundary cases: zero products, boundary component, S=0, identically zero terminal: PASS")


def main():
    check("quartic",x+u3**4,10)
    check("mixed",u3**3+u2*u3+u0+x*z,3)
    check("linear",u3+x,3)
    boundaries()
    print("No proper-terminal-cut or mixed-volume counting claim follows from these identities.")

if __name__ == '__main__':
    main()
