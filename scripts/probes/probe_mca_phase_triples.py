#!/usr/bin/env python3
"""Bound within-phase projection sizes using relaxed triples.

Run with uv run --python 3.12 --with python-flint python <this script>.
See mca-phase-collisions.md. Requires a C++17 compiler.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from probe_mca_phase_collisions import primes, BLS, M, V, Q, require


def tuples(d):
    return list(product((0,1), repeat=d))


def differences(xs):
    return tuple(xs[0]-x for x in xs[1:])


def transitions(d):
    """For each carry and inactivity vector, find both child menus."""
    qs = sorted({differences(x) for x in tuples(d)})
    steps = []
    for i,q in enumerate(qs):
        for b in tuples(d):
            children = [[],[]]
            for choices in product(*[(0,) if e else (-1,1) for e in b]):
                delta = differences(choices)
                for h,sign in enumerate((1,-1)):
                    val = tuple(x+sign*a for x,a in zip(delta,q))
                    if all(x % 2 == 0 for x in val):
                        child = tuple(x//2 for x in val)
                        if child in qs:
                            children[h].append(qs.index(child))
            if all(children):
                mask = sum(e << j for j,e in enumerate(b))
                steps.append((i,mask,*children))
    return qs, steps, qs.index((0,)*(d-1))


def frequencies(d):
    """Orbits of odd dilations on the character group."""
    used = set()
    for f in product(range(128),repeat=d-1):
        if f not in used:
            orbit = {tuple(g*x % 128 for x in f) for g in range(1,128,2)}
            used.update(orbit)
            yield len(orbit),f


def moment(binary, d):
    qs,steps,start = transitions(d)
    freqs = list(frequencies(d))
    require(sum(n for n,f in freqs) == 128**(d-1), "orbits")
    lines = [f"{2**d} {len(qs)} {start} {len(steps)} {len(freqs)}"]
    for i,b,l,r in steps:
        lines.append(' '.join(map(str,[i,b,len(l),*l,len(r),*r])))
    for n,f in freqs:
        exps = [sum(x*y for x,y in zip(f,q)) % 256 for q in qs]
        lines.append(' '.join(map(str,[n,*exps])))
    bound = 5**63 * 2**(31*(d-1))
    moduli = list(primes(bound))
    lines.extend(f"{p} {z}" for p,z in moduli)
    proc = subprocess.run([binary],input="\n".join(lines)+"\n",text=True,
                          stdout=subprocess.PIPE,check=True)
    count, modulus, scale = 0, 1, 2**d*128**(d-1)
    for (p,_),line in zip(moduli,proc.stdout.splitlines(),strict=True):
        prime,x = map(int,line.split())
        require(p == prime,"output order")
        count += modulus*((x-count*scale)*pow(scale*modulus,-1,p) % p)
        modulus *= p
    require(count <= bound < modulus, "CRT range")
    print(f"Moment {d}, {len(freqs)} frequencies, {count}")
    return count


def fourier_bound(d):
    """Unnormalized character error, without any joint phase constraint."""
    qs,steps,start = transitions(d)
    scale = 2**16
    menus = []
    for i,b,l,r in steps:
        u,v = Counter(l),Counter(r)
        require(max(*u.values(),*v.values()) <= 2, "edge multiplicity")
        menus.append((i,b,u,v))

    def majorant(a,b):
        w = []
        for j in range(128):
            r = (a*j+128*b) % 256
            x = 3*min(r,256-r)
            num = scale*(24*256**4-12*256**2*x**2+x**4)
            w.append((num+12*256**4-1)//(12*256**4))

        def visit(j):
            out = [[0]*2**d for _ in qs]
            if j % 2:
                out[start][0] = 1
                return out
            l,r = j//2,128-j//2
            left,right = visit(l),visit(r)
            for i,z,u,v in menus:
                for t in range(2**d):
                    x = sum((w[l] if k == 2 else scale)*left[s][t^z] for s,k in u.items())
                    y = sum((w[r] if k == 2 else scale)*right[s][t^z] for s,k in v.items())
                    out[i][t] += x*y
            return out
        return visit(64)[start][0]

    error = 0
    for a in (0,1,2,4,8,16,32,64,128):
        for b in (0,1):
            if a or b:
                error += majorant(a,b)*(1 if a == 0 else 128//a)
    return error//scale**126 + 1


def arithmetic(moments):
    v,q,c = moments
    triple = c-3*q+2*v
    require(0 <= triple and triple % 6 == 0, "ordered triples")
    err1,err2,err3 = [fourier_bound(d) for d in (1,2,3)]
    print(f"Ordered triples of distinct orientations {triple}")
    print(f"Character errors {err1}, {err2}, {err3}")
    cap = (9*(V+err1)-3*(Q-err2)+triple+err3)//(6*256)
    g = 2291
    w,rem = divmod(M,g)
    lines = 2003302677179528193446423423
    require((g-1)*cap > 2*M*g*lines, "monotonicity")
    old = w*cap + (2*M*M+2*M*rem*lines)//(g-1)
    last = (2*M+1)**2*2**37 + 2*M*2**84 + (2*M//(g-1))*2**96
    print(f"Combined projection bound {cap}, label bound {old+last+1} at g={g}")
    require(old+last+1 <= BLS//2**128, "mixed upper bound")


if __name__ == '__main__':
    for g in range(1,256,2):
        def parity(j):
            return ((g-1)//2+g*j//256) % 2
        for j in range(2,128,2):
            require(parity(j) == parity(j//2)^parity(128-j//2), "weight parity")
    with TemporaryDirectory() as folder:
        binary = Path(folder)/'triples'
        subprocess.run(['c++','-O3','-std=c++17',Path(__file__).with_suffix('.cpp'),
                        '-o',binary],check=True)
        arithmetic([moment(binary,d) for d in (1,2,3)])
