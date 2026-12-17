"""Independent finite controls for joint-caps-half and its frozen predecessor.

Small chart matrices are controls, not evidence extrapolated to production.
Production certificates use the written characteristic-uniform rank theorem.
"""
import argparse
import json
import resource
from fractions import Fraction as F
from itertools import product
from math import comb,prod
from pathlib import Path
from unittest.mock import patch
from . import joint_caps_half as j
from . import fibre_moments as fm


def matrix(m, exps, prime):
    # Build the actual expansion Y_l -> Y_{l-1}+T Y_l, then eliminate
    # all T^level multiples modulo T^m. No triangular-rank routine is used.
    basis = {}
    for e in exps:
        expansion = {}
        for ks in product(*(range(t+1) for t in e[1:])):
            power = e[0]+sum(ks)
            out = (e[0]+e[1]-ks[0],ks[0]+e[2]-ks[1],
                   ks[1]+e[3]-ks[2],ks[2]+e[4]-ks[3],ks[3])
            c = prod(comb(t,k) for t,k in zip(e[1:],ks)) % prime
            if c:
                expansion[out,power] = c
        for shift in range(m):
            col = {(out,p+shift):c for (out,p),c in expansion.items() if p+shift < m}
            while col:
                pivot = max(col)
                if pivot not in basis:
                    inv = pow(col[pivot],-1,prime)
                    basis[pivot] = {key:v*inv % prime for key,v in col.items()}
                    break
                factor = col[pivot]
                for key,value in basis[pivot].items():
                    new = (col.get(key,0)-factor*value) % prime
                    if new:
                        col[key] = new
                    else:
                        col.pop(key,None)
    return len(basis)


def charts():
    cases = 0
    for V,W,c,m in product((2,3),(3,5),(0,1),(2,4)):
        for h,h2 in ((V,2*V),(V+1,2*V+1),(2*V,3*V)):
            exps = [e for e in product(range(V+1),repeat=5)
                if sum(e) <= V and sum(i*v for i,v in enumerate(e)) <= W and
                e[4] <= c and sum(e)+sum(e[1:]) <= h and
                2*sum(e)+sum(e[1:]) <= h2]
            direct = (len(exps),sum(sum(e) for e in exps),
                      sum(sum(i*v for i,v in enumerate(e)) for e in exps))
            for k in (101,100003):
                j.require(j.moments(W,V,c,h,h2,k) == direct, "literal two-cap monomials")
            rank = j.rank(m,W,V,c,h,h2,101)
            j.require(rank == j.rank(m,W,V,c,h,h2,100003), "two-cap cone specialization")
            for prime in (2,3,101):
                j.require(matrix(m,exps,prime) == rank, ("actual two-cap chart",V,W,c,m,h,h2,prime))
            cases += 1
    print('PASS two-cap matrices',cases,'supports',3*cases,'matrices',flush=True)
    return cases


def quadratics():
    fm.signed.nr.nm.bands(2)
    fm.signed.tr.bands()
    states = fm.states(6,(1,)*11+(2,)*3)
    j.require(len(states) == 7849, "complete target states")
    out = []
    # Audit the old certificate too, independently of fm.row's discriminant test.
    coeffs = [fm.CERTIFICATES[6,(1,)*11+(2,)*3],*j.MOMENT_PRICES]
    for co in coeffs:
        c,s,Q,z0,z1,z2,u0,u1 = co
        j.require(20*z0+3*z1+u0 <= fm.M and 11*z1+4*z2+u1 <= 2*fm.M,
                  "two exact height columns")
        vals = []
        for g,h,cc in states:
            C = c+fm.M*h+z0*cc[0]+z1*cc[1]+z2*cc[2]
            T = s-fm.M*g+u0*cc[3]+u1*cc[4]
            x = min(F(1),max(F(0),F(-T,2*Q)))
            value = C+T*x+Q*x*x
            j.require(min(C,C+T+Q,value) >= 0, ("quadratic minimum",co,g,h,cc))
            vals.append((value,g,h,cc,x))
        value,g,h,cc,x = min(vals)
        if co in j.MOMENT_PRICES:
            j.require(value < 1, "one-unit intercept countercontrol")
        out.append(dict(prices=co,minimum=str(value),state=[g,h,cc],x=str(x)))
    print('PASS quadratic minima',len(states)*len(coeffs),'and two one-unit countercontrols',flush=True)
    return out


def frozen(path):
    report = json.loads(path.read_text())
    a = j.a
    checks = report['checks']
    A = 722296513
    j.require(report['summary']['first_failure_at_least'] == a.N-A+1 == 351445312,
              "frozen inclusive endpoint")
    j.require(len(report['bounds']) == 268 and len({tuple(r[:3]) for r in report['bounds']}) == 268,
              "frozen distinct profiles")
    j.require(all(0 < r[3] < j.REGULAR for r in report['bounds']), "frozen population bounds")
    low = checks['low']
    j.require(len(low['moment_rows']) == 1208 and max(r[1] for r in low['moment_rows']) == 32,
              "frozen actual section maximum")
    for q,w,d,bill in low['charges']:
        if w not in (9,10):
            continue
        from . import fibre_low_weight as old
        nr = old.af.s.nr
        section = max(59 if w == 9 else 19,32)
        small = section*q*old.ep.phi(d,w,max(nr.v,old.SOURCEM[2]),max(nr.W,old.SOURCEM[1]))
        _,W,V,_,_ = old.af.s.old.pr.L_ROW
        large = q*old.ep.phi(d,w,V,W)
        # Some profiles have independent cheaper cuts; do not require equality
        # to this particular available cut. Check that the recomputed bill fits.
        bound = __import__('math').ceil(max(small,large)*(a.D+81)**3)+2*d
        j.require(bound < j.REGULAR, "independent 32-section bill")
    for row in checks['25']['rows']:
        raw = row['raw']
        price = F(row['price_num'],row['price_den'])
        C = [F(v,a.N) for v in raw['debits']]
        M = max(C)
        Mt = max(v-price*g for g,v in enumerate(C))
        margin = raw['left']-(a.N-A)*M-A*Mt-price*(24*a.D+A-7)
        j.require(margin > 0 and raw['excess_coefficient'] >= price,
                  "independent frozen marked comparison")
        j.require(margin*row['price_den'] == row['surplus'], "frozen scaling")
    limiting = max(checks['25']['rows'],key=lambda r:r['least_integer_marking'])
    j.require((limiting['q'],limiting['grade']) == (2,32), "frozen limiting row")
    sp = limiting['support']
    actual = a.comparison(A,25,2,32,sp[3],100003,limiting['rho'],limiting['order'],tuple(sp[:3]))
    j.require(actual == limiting['raw'], "fresh production limiting counts")
    print('PASS frozen audit: 268 profiles, 32-section bills, 24 marked rows, fresh limiting counts',flush=True)


def transfer():
    """Exact failure of transplanting these fixed prices to the other rates."""
    rows = []
    for denominator,A in ((2,j.HITS),(4,474079600),(8,310672119),(16,204297453)):
        D = j.a.N//denominator-1
        for index,(c,s,Q,z0,z1,z2,u0,u1) in enumerate(j.MOMENT_PRICES):
            bill = F(j.a.N*c+A*s+D*(110*z0+33*z1+6*z2+u0+u1),fm.M)
            bill += F(Q*A*A,j.a.N*fm.M)
            B = 22*D+A-6-bill
            j.require((B > 0) == (denominator == 2), "fixed-price transfer sign")
            rows.append(dict(rate_denominator=denominator,agreements=A,index=index,
                             intercept=str(B),floor=B.numerator//B.denominator))
    print('PASS all-rate fixed-price transfer signs',flush=True)
    return rows


def descents():
    from . import curvature_descent as cd
    out = []
    with patch.object(cd.ep.hl,'count',fm.signed.dp.cached_counter()):
        for A,expected in ((j.HITS,[0,7]),(722283000,[0,0])):
            src = cd.source(fm.SOURCE,A)
            mass = cd.mass(fm.SOURCE,23,9,1,81)
            curves = [fm.row(6,(1,)*11+(2,)*3,co,A)[:2] for co in j.MOMENT_PRICES]
            single = [len(cd.schedule(src,[curve],mass,A,fm.SOURCE[0],limit=1000))
                      for curve in curves]
            j.require(single == expected, "single-certificate recurrence controls")
            rows,choices = j.switching_schedule(src,curves,mass,A,fm.SOURCE[0])
            j.require(len(rows) == 5 and choices == [0,1,1,1], "switching recurrence controls")
            out.append(dict(agreements=A,single_lengths=single,rows=rows,choices=choices))
    print('PASS alternative-certificate descent and single-certificate controls',flush=True)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument('--frozen-report',type=Path)
    p.add_argument('--report',type=Path)
    args = p.parse_args()
    j.require(__debug__, "Run without -O")
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
    result = dict(chart_supports=charts(),quadratics=quadratics(),transfer=transfer(),descents=descents())
    if args.frozen_report:
        frozen(args.frozen_report)
        result['frozen_audit'] = True
    if args.report:
        args.report.write_text(json.dumps(result,indent=2)+'\n')

if __name__ == '__main__':
    main()
