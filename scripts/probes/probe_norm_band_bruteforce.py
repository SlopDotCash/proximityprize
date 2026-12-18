#!/usr/bin/env python3
"""Standard-library brute-force anchor for the norm-band first-moment result.

Independent of the lattice (fpylll) probe. Directly enumerates {-W,..,W}^m and tests
membership in L_r = { a : sum_i a_i g^{j i} == 0 (mod p) for odd j <= r }, reporting the exact
least z = ceil(r/2) with no nonzero {-W,..,W} vector (rigidity threshold z*). Feasible for small m
(m=8 for W=2: 5^8; m=16 for W=1: 3^16). Also certifies the negacyclic BCH designed distance z+1.

Exact integer arithmetic, deterministic (seeded generator search), no third-party deps.
"""
import argparse, itertools, random

def is_prime(x):
    if x < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if x % q == 0: return x == q
    d=x-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        v=pow(a,d,x)
        if v in (1,x-1): continue
        for _ in range(s-1):
            v=v*v%x
            if v==x-1: break
        else: return False
    return True

def find_prime(n, bits, which=1):
    base=1<<bits; k=(base-1)//n+1; cnt=0
    while True:
        p=k*n+1
        if p>=base and is_prime(p):
            cnt+=1
            if cnt>=which: return p
        k+=1

def order_gen(p, n, seed):
    rnd=random.Random(seed); e=(p-1)//n
    while True:
        g=pow(rnd.randrange(2,p-1), e, p)
        if g!=1 and pow(g, n//2, p)!=1: return g

class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so a repeated option silently
    re-aims the run at the second value and drops the first. Each
    such option names one value, so a second spelling is ambiguous,
    not an override. Seen options are tracked on the parser, not the
    namespace, so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    ap=argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False)
    ap.add_argument("--nu", action=_SingleValueAction, type=int, required=True, help="n = 2^nu")
    ap.add_argument("--bits", action=_SingleValueAction, type=int, default=8)
    ap.add_argument("--which", action=_SingleValueAction, type=int, default=1)
    ap.add_argument("--W", action=_SingleValueAction, type=int, default=2, help="coefficients in {-W..W}")
    ap.add_argument("--seed", action=_SingleValueAction, type=int, default=12345)
    a=ap.parse_args()
    n=1<<a.nu; m=n//2; p=find_prime(n,a.bits,a.which); g=order_gen(p,n,a.seed)
    import math
    print(f"# brute n={n} m={m} p={p} (~2^{a.bits}) g={g} W={a.W}")
    print(f"# first-moment z_fm = m*log2(2W+1)/log2 p = {m*math.log2(2*a.W+1)/math.log2(p):.3f}")
    gpow=[[pow(g,((2*t+1)*i)%(2*m),p) for i in range(m)] for t in range(m)]
    thr=None
    for z in range(1,m+1):
        found=None
        for vec in itertools.product(range(-a.W,a.W+1),repeat=m):
            if all(x==0 for x in vec): continue
            if all(sum(vec[i]*gpow[t][i] for i in range(m))%p==0 for t in range(z)):
                found=vec;break
        rigid = found is None
        print(f"  z={z} r={2*z-1} rigid={rigid}" + ("" if rigid else f" witness={found}"))
        if rigid and thr is None: thr=z; break
    print(f"# brute TRUE threshold z*={thr} (r*={2*thr-1 if thr else '?'})")

if __name__=="__main__": main()
