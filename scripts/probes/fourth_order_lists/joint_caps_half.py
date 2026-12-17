"""Exact joint-cap and switching-moment half-rate LIST certificate.

See joint-caps-half.md. Inherited geometry remains written, not an end-to-end
Lean theorem. No optimizer or external report is needed for verification.
"""
import argparse
import json
import resource
from fractions import Fraction as F
from functools import cache
from math import ceil
from multiprocessing import get_context
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
from . import marked_contact_half as prior

a = prior.a
fc = a.fc
require = a.require
HITS = 722292558
REGULAR = a.REMAINING
PIECES = prior.PIECES
MOMENT_PRICES = (
    (23649785123, -64159291206, 60924792956, 42648611, 14197283,
     294885997, 77542909, 124643083),
    (4851702451, -8879907179, 19867834757, 38161398, 52065777,
     244260271, 72296565, 85110252),
)

@cache
def moments(W, V, c, h, h2, k):
    box = [(0,V),(0,W),(0,W),(0,W),(0,c),(1,max(W,V,1))]
    cuts = [a.t-V, a.p-W, a.t+a.x-h, 2*a.t+a.x-h2]
    return tuple(fc.count(box, cuts+[a.ell-z], k) for z in (1,a.t,a.p))

@cache
def rank(b, W, V, c, h, h2, k):
    return fc.rank(b,W,V,c,((1,1,h),(2,1,h2)),k)[2]


def comparison(A, q, nu, eta, sp, k):
    W,V,c,h,h2,b,rho = sp
    require(4*c <= W <= V < a.D+1-2600 and h >= V and h2 >= 2*V,
            "two-cap source")
    require(4*(c-q) <= W-11 <= V-25 and h-nu >= V-25 and
            h2-eta >= 2*(V-25), "two-cap multiplier")
    require(b*a.N+5 < a.BUDGET and b > (rho+1)*36, "characteristic and orders")
    Z,T,U = moments(W,V,c,h,h2,k)
    Y,Tp,Up = moments(W-11,V-25,c-q,h-nu,h2-eta,k)
    z = Z-Y
    require(0 < rho*z < Y, "positive quotient and excess")
    return dict(Z=Z,T=T,U=U,Y=Y,Tprime=Tp,Uprime=Up,z=z,
        left=(A*b-rho*(24*a.D+A-7))*z-a.D*(T-Tp)+U-Up+(25*a.D-11)*Y,
        denominator=(b-rho)*z,excess_coefficient=Y-rho*z,
        debits=[a.N*(rank(b-rho*g,W,V,c,h,h2,k)-
                rank(b-(rho+1)*g,W-11,V-25,c-q,h-nu,h2-eta,k))
                for g in range(37)])


def support(q, nu, eta):
    W,V,c,h,b,rho = a.schedule(25,q,nu)
    if nu == 30:
        b, rho, gap = 908000, 9516, 15000
    elif nu == 31:
        gap = 35000
    else:
        if q == 2:
            h = 1254000
        gap = 15000 if eta <= 55 else 35000
        rho = ({53:9524,54:9516,55:9508,56:9508,57:9508} if q == 1 else
               {53:9515,54:9507,55:9499,56:9494,57:9494})[eta]
    return W,V,c,h,V+h-gap,b,rho


def degree25(A):
    out = dict(hits=A,rows=[],fine_rows=[])
    for q in (1,2):
        for nu in range(25,37):
            fine = []
            if nu in (31,32) or (q,nu) == (2,30):
                etas = range(max(50,2*nu-11),26+nu)
                for eta in etas:
                    sp = support(q,nu,eta)
                    raw = comparison(A,q,nu,eta,sp,101)
                    require(raw == comparison(A,q,nu,eta,sp,100003), "two-cap specialization")
                    r = prior.priced_row(A,25,raw)
                    require(r == prior.priced_row(A,25,raw,True), "independent price breakpoints")
                    r.update(eta=eta,support=list(sp),raw=raw)
                    fine.append(r)
            else:
                W,V,c,h,b,rho = a.schedule(25,q,nu)
                if nu == 30:
                    b,rho = 908500,9507
                raw = a.comparison(A,25,q,nu,h,101,rho,b,(W,V,c))
                require(raw == a.comparison(A,25,q,nu,h,100003,rho,b,(W,V,c)), "old specialization")
                r = prior.priced_row(A,25,raw)
                r.update(eta=None,support=[W,V,c,h,b,rho],raw=raw)
                fine.append(r)
            require(all(r['surplus'] > 0 for r in fine), ("fine comparisons",q,nu))
            W,V,c = fine[0]['support'][:3]
            charge = ceil(F(8,3)*(a.D+81)**3*F(fc.phi288(25,12,25,11,V,W),288))
            require(charge < REGULAR, "enclosing section charge")
            for r in fine:
                r.update(degree=25,q=q,grade=nu,charge=charge)
            out['fine_rows'].extend(fine)
            out['rows'].append(dict(degree=25,q=q,grade=nu,charge=charge,
                surplus=min(r['surplus'] for r in fine),
                least_integer_marking=max(r['least_integer_marking'] for r in fine)))
            print('PASS joint grade',q,nu,out['rows'][-1]['least_integer_marking'],flush=True)
    out['least_integer_marking'] = max(r['least_integer_marking'] for r in out['rows'])
    out['maximum_charge'] = max(r['charge'] for r in out['rows'])
    require(len(out['fine_rows']) == 47, "complete finer inventory")
    require(out['least_integer_marking'] == HITS, "fixed joint-cap endpoint")
    return out


def marked_cutoff(low, old_cutoff):
    u,e,er = low.af.u,low.af.e,low.af.er
    m,W,V,c,j,rho = e.AFFINE[22]
    p,q,z,Y,constant = u.supports(22,(m,W,V,c))
    b = m+rho*j
    costs = [er.rank(b-rho*g,p)-er.rank(b-(rho+1)*g,q) for g in range(31)]
    require(all(costs[g] == low.ep.hl.rank(b-rho*g,*p,k=101)[2]-
        low.ep.hl.rank(b-(rho+1)*g,*q,k=101)[2] for g in range(31)), "cutoff rank specialization")
    budget = 21*low.D+low.A-4
    left = (low.A*b-rho*budget)*z+constant+(22*low.D-8)*Y
    sigma,peak = Y-rho*z,max(costs)
    require((low.N*peak-left)//sigma+1 == old_cutoff, "unchanged old cutoff")
    choices = []
    for price in prior.prices(costs,sigma):
        if price >= sigma:
            continue
        tilted = max(v-price*g for g,v in enumerate(costs))
        margin = left-(low.N-low.A)*peak-low.A*tilted-price*budget
        cut = max(0,(-margin)//(sigma-price)+1)
        choices.append((cut,price,margin,sigma-price))
    cut,price,margin,slope = min(choices)
    require(0 < cut <= old_cutoff and margin+slope*cut > 0 and
            margin+slope*(cut-1) <= 0, "exact excess boundary")
    low.REPORT['joint_cutoff'] = dict(old=old_cutoff,new=cut,price=str(price),
        margin=str(margin),slope=str(slope))
    print('PASS marked excess cutoff',low.REPORT['joint_cutoff'],flush=True)
    return cut


def switching_schedule(src, curves, L, A, m, safety=10000):
    """Alternative certificates for ONE pattern: choose a valid one each step."""
    Z,S,J,K,ell = src
    gamma = A-a.D+4
    bound = max(0,gamma-S//L+safety)
    require(bound < gamma and all(q > 0 for _,q in curves), "switching initial range")
    rows = [(0,int(bound),None,int((S-(gamma-bound)*L)//(m*Z)))]
    choices = []
    while bound and len(rows) < 100:
        candidates = []
        for idx,(B,Q) in enumerate(curves):
            price = min(60000,(B-bound-safety)*10**7//(a.N*Q))
            if price <= 0:
                continue
            variance = F(price,10**7)
            require(0 < variance <= F(1,144), "switching variance range")
            T = S+(int(a.N*ell*variance)-A)*Z-a.N*(J*ell**2*variance/2+F(K*ell,12))
            nxt = max(0,gamma-T//L+safety)
            if nxt >= bound:
                continue
            gap = B-a.N*Q*variance-bound
            require(gap > 0 and T > (gamma-nxt)*L, "switching overlap")
            candidates.append((nxt,idx,price,gap,T))
        require(candidates, ("no switching progress",bound))
        nxt,idx,price,gap,T = min(candidates)
        choices.append(idx)
        rows.append((int(price),int(nxt),int(gap),int((T-(gamma-nxt)*L)//(m*Z))))
        bound = nxt
    require(bound == 0 and all(r[3] > 0 for r in rows), "complete switching descent")
    return rows,choices


def low_part(A):
    from . import fibre_low_weight as low
    original = low.cd.schedule
    target = (6,(1,)*11+(2,)*3)
    calls = []
    def schedule(src,curves,L,hits,m,*args,**kwargs):
        if len(curves) != 1 or curves[0][1] != F(3657,100):
            return original(src,curves,L,hits,m,*args,**kwargs)
        B,Q,_ = low.fm.row(*target,low.fm.CERTIFICATES[target],hits)
        if curves != [(B,Q)]:
            return original(src,curves,L,hits,m,*args,**kwargs)
        fresh = [low.fm.row(*target,co,hits) for co in MOMENT_PRICES]
        require(all(n == 7849 for _,_,n in fresh), "complete marked-fibre states")
        rows,choices = switching_schedule(src,[(b,q) for b,q,_ in fresh],L,hits,m)
        calls.append(1)
        low.REPORT['switching'] = dict(prices=MOMENT_PRICES,states=7849,
            curves=[(str(b),str(q)) for b,q,_ in fresh],rows=rows,choices=choices)
        print('PASS switching moment',len(rows),'sections',choices,flush=True)
        return rows
    with patch.object(low,'graded_reserved',lambda cutoff: reserved(low,cutoff)), \
         patch.object(low.cd,'schedule',schedule):
        cover = low.verify(A)
    require(len(calls) == 1 and len(cover) == 55, "switching pattern and complete low coverage")
    require(len(low.REPORT['moment_rows']) == 1208 and
            max(n for _,n in low.REPORT['moment_rows']) == 10, "complete moment section billing")
    return low.REPORT


def part(name):
    resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
    require(__debug__, "Run without -O")
    if name == 25:
        return degree25(HITS)
    if name == 'low':
        return low_part(HITS)
    from . import combined_722298 as inherited
    inherited.HITS = HITS
    return inherited.part(name)

# Reserved comparison and inventory assembly adapted from marked_contact_half.
def reserved(low, cutoff):
    """Recheck all three grades with a larger total-degree cap, same bill."""
    u, er, ep = low.af.u, low.af.er, low.ep
    M, D, N, A = u.M, low.D, low.N, low.A
    cutoff = marked_cutoff(low, cutoff)
    m, W, v, c, H, d, j = 266125, 232935, 361407, 46981, 799000, 22, 17
    require(W <= low.SOURCE8[1] and v <= low.SOURCE8[2], "unchanged section charge")
    require(4*c <= W <= v < D + 1 - 2600 and 2*m*N + 5 < ep.BUDGET, "reserved guards")
    _, ds, _, states, _ = er.ceilings(8, (1,)*13)
    require(ds == [13] and len(states) == 1992, "complete Newton states")
    prior.newton_controls(low, states)
    cap = max(16*g - 38*h - cs[0] for g, cs, h in states)
    require(cap == 162, "joint contact/content/pair cap")
    sp = (W, v, c, ((2, 1, H),))
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), sp[3])
    R = er.rank(m, sp)
    require(R == ep.hl.rank(m, *sp, k=101)[2], "source rank specialization")
    for mu in (50, 51, 52):
        require(4*(c-1) <= W-8 <= v-d and H-mu >= 2*(v-d), "reserved multiplier")
        mp = (W-8, v-d, c-1, ((2, 1, H-mu),))
        Y, t, b = ep.hl.dimensions(SimpleNamespace(W=W-8, v=v-d, c=c-1), mp[3])
        require(Z > Y > 0, "reserved quotient")
        for order in (m-j, m-j-1):
            require(er.rank(order, mp) == ep.hl.rank(order, *mp, k=101)[2],
                    "multiplier rank specialization")
        slope = er.rank(m-j, mp) - er.rank(m-j-1, mp)
        require(0 <= slope <= Y, "supporting slope")
        offset = R - er.rank(m-j, mp) - j*slope
        price = F(M*slope, 16*Y)
        cp = 38*price
        require(cp >= M and 24*price <= cp, "content and pair heights")
        debit = max(M*(offset+slope*g)-Y*(cp*h+price*cs[0]) for g, cs, h in states)
        require(debit == M*offset + F(M*slope*162, 16), "sharp joint debit")
        left = m*A*(Z-Y)-D*(T-t)+U-b+(21*D-8)*Y
        surplus = M*left-Y*price*156*D-N*debit-Y*(cp-M)*(cutoff+D)
        require(surplus > 0, ("reserved comparison", mu))
        record = dict(grade=mu, floor=int(surplus//(M*Y)), states=len(states),
                      price_num=price.numerator, price_den=price.denominator,
                      support=[m,W,v,c,H], cutoff=cutoff, joint_cap=cap)
        low.REPORT.setdefault("marked_reserved", []).append(record)
        # Preserve the report schema consumed by the inherited coverage checks.
        low.REPORT.setdefault("graded_reserved", []).append([mu, record["floor"], len(states)])
        print("PASS joint reserved", record, flush=True)


def combine(results):
    from . import graded_moments as kernel, combined_722349 as earlier
    universe = frozenset(earlier.outer.old.ref.rs.TERMINAL)
    require(len(universe) == 268 and universe == kernel.TERMINAL, "two residual inventories")
    require(kernel.REMAINING == REGULAR == earlier.outer.old.ref.REMAINING, "reserve")
    require(earlier.outer.old.ref.rs.ap.A == 722000000 <= HITS, "residual marking")
    bounds = {}
    def add(key, bill, source):
        require(key in universe and key not in bounds, ("unique case", key))
        require(type(bill) is int and 0 < bill < REGULAR, ("population", key, bill))
        bounds[key] = (bill, source)
    initial = results["initial"]
    require(initial["hits"] == 722283000 <= HITS, "initial marking")
    cuts = initial["primary"]
    require([(r["w"],r["d"]) for r in cuts] ==
            [(8,40),(9,37),(10,35),(11,31),(12,28),(13,23)], "initial cuts")
    for key in sorted(universe):
        _, w, d = key
        bills = [r["charge"] for r in cuts if w >= r["w"] and d >= r["d"]]
        if bills:
            add(key, min(bills), "primary")
    require(len(bounds) == 172, "primary count")
    for r in initial["affine"]:
        add((r["q"],r["w"],r["d"]),r["charge"],"boundary affine")
    for r in initial["upper_boundary"]:
        for q in r["q"]:
            add((q,r["w"],r["d"]),r["charge"],"upper weights")
    for r in initial["boundary"]:
        for q in r["q"]:
            add((q,12,r["d"]),r["population_bound"],"boundary twelve")
    remaining = universe - bounds.keys()
    require(len(remaining) == 68 and set(initial["remaining"]) == remaining, "tail partition")
    low = {(q,w,d):bill for q,w,d,bill in results["low"]["charges"]}
    require(len(low) == 55 and len(low.keys() & remaining) == 48, "low intersection")
    for key in sorted(remaining):
        if key[1] <= 10:
            add(key,low[key],"marked low weights")
    for r in results["early"]["rows"]:
        require(r["agreements"] == HITS and not r["failed"], "early marking")
        for q in (1,2):
            add((q,11,r["degree"]),r["charge"],"graded eleven")
    for d in range(25,29):
        report = results[d]
        require(report["hits"] == HITS and report["least_integer_marking"] <= HITS,
                "late marking")
        for q in (1,2):
            rows = [r for r in report["rows"] if r["q"] == q]
            require([r["grade"] for r in rows] == list(range(d,d+12)), "grade coverage")
            require(all(r["degree"] == d and r["surplus"] > 0 for r in rows), "late strictness")
            add((q,11,d),max(r["charge"] for r in rows),"marked eleven" if d == 25 else "affine eleven")
    require(results["twelve"]["hits"] == 722000000 <= HITS, "twelve marking")
    for d,bill in results["twelve"]["population_bounds"].items():
        for q in (1,2):
            add((q,12,d),bill,"weight twelve")
    require(bounds.keys() == universe, "all 268 triples")
    require(a.N-HITS+1 == 351449267 and 351449267-351445312 == 3955, "endpoint gain")
    require(6*HITS >= a.N and 10*(HITS-a.D-1) >= a.N, "geometric marking guards")
    summary = dict(agreements=HITS,first_failure_at_least=a.N-HITS+1,gain=3955,
                   inventory=len(bounds),regular_population=REGULAR,
                   largest_bound=max(v[0] for v in bounds.values()),
                   largest_tail_bound=max(bounds[key][0] for key in remaining))
    print("PASS complete joint-cap LIST certificate", summary, flush=True)
    return dict(summary=summary,bounds=[[*key,*bounds[key]] for key in sorted(bounds)],checks=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=(1,2,3,4), default=1)
    parser.add_argument("--part", choices=tuple(map(str,PIECES)))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "Run without -O")
    if args.part:
        name = int(args.part) if args.part.isdigit() else args.part
        report = part(name)
    else:
        with get_context("spawn").Pool(args.jobs,maxtasksperchild=1) as pool:
            results = dict(zip(PIECES,pool.map(part,PIECES,chunksize=1),strict=True))
        report = combine(results)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
