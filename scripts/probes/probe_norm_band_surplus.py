#!/usr/bin/env python3
"""Distribution of the count of short {-W..W} vectors in the Step-B ideal a_r over many primes.

The first-moment law (see norm-band-first-moment.md, digit-rigidity-generalized-fermat.md) predicts
count ~ (2W+1)^m / p^z. Generalized Fermat primes p = g^m + 1 are DEFICIT outliers (fewer vectors,
more rigid). The security-relevant question for the list floor is the opposite tail: is there any
prime with a SURPLUS -- count >> first moment -- at which structured rigidity fails earlier than the
counting line? This probe counts exactly, by meet-in-the-middle, over a sweep of primes p == 1 (mod 2m)
and reports the count distribution and the extreme deficit/surplus outliers.

Exact integer arithmetic, deterministic, standard library only.
"""
import argparse, itertools, random, math
from collections import defaultdict

def is_prime(x):
    if x<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if x%q==0: return x==q
    d=x-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        v=pow(a,d,x)
        if v in (1,x-1): continue
        for _ in range(s-1):
            v=v*v%x
            if v==x-1: break
        else: return False
    return True

def order_gen(p,n,seed):
    rnd=random.Random(seed); e=(p-1)//n
    while True:
        g=pow(rnd.randrange(2,p-1),e,p)
        if g!=1 and pow(g,n//2,p)!=1: return g

def count_vectors(m,p,g,z,W):
    """Exact count of nonzero a in {-W..W}^m with sum_i a_i g^{(2t-1) i} == 0 mod p, t=1..z.
    Meet-in-the-middle over two halves. Returns the count (excluding a=0)."""
    half=m//2
    # syndrome vector of length z for a basis coordinate i: (g^{(2t-1) i} mod p)
    syn=[[pow(g,((2*t+1)*i)%(2*m),p) for t in range(z)] for i in range(m)]
    # enumerate left half (coords 0..half-1), bucket by syndrome tuple
    left=defaultdict(int)
    rngW=range(-W,W+1)
    for vec in itertools.product(rngW,repeat=half):
        s=tuple(sum(vec[i]*syn[i][t] for i in range(half))%p for t in range(z))
        left[s]+=1
    # enumerate right half (coords half..m-1), match negative syndrome
    total=0
    for vec in itertools.product(rngW,repeat=m-half):
        s=tuple((-sum(vec[j]*syn[half+j][t] for j in range(m-half)))%p for t in range(z))
        c=left.get(s)
        if c: total+=c
    return total-1  # remove a=0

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
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter,allow_abbrev=False)
    ap.add_argument("--nu",action=_SingleValueAction,type=int,required=True)
    ap.add_argument("--W",action=_SingleValueAction,type=int,default=2)
    ap.add_argument("--z",action=_SingleValueAction,type=int,required=True)
    ap.add_argument("--nprimes",action=_SingleValueAction,type=int,default=200)
    ap.add_argument("--around",action=_SingleValueAction,type=int,default=16,help="center prime size ~2^around")
    ap.add_argument("--seed",action=_SingleValueAction,type=int,default=7)
    a=ap.parse_args()
    n=1<<a.nu; m=n//2
    fm=(2*a.W+1)**m
    print(f"# n={n} m={m} W={a.W} z={a.z}  sweeping {a.nprimes} primes p==1(mod {n}) near 2^{a.around}")
    base=1<<a.around; k=(base-1)//n+1
    primes=[]
    kk=k
    while len(primes)<a.nprimes:
        p=kk*n+1
        if is_prime(p): primes.append(p)
        kk+=1
    results=[]
    for p in primes:
        g=order_gen(p,n,a.seed)
        c=count_vectors(m,p,g,a.z,a.W)
        exp=fm/p**a.z
        results.append((p,g,c,exp))
    cs=[r[2] for r in results]; exps=[r[3] for r in results]
    ratios=[(c+1e-9)/(e+1e-9) for c,e in zip(cs,exps)]
    mean_c=sum(cs)/len(cs); mean_e=sum(exps)/len(exps)
    print(f"# mean count={mean_c:.1f}  mean first-moment={mean_e:.1f}  mean ratio={sum(ratios)/len(ratios):.4f}")
    print(f"# count: min={min(cs)} max={max(cs)}  (first moment {mean_e:.1f})")
    # extremes
    srt=sorted(results,key=lambda r:(r[2]+1)/(r[3]+1e-9))
    print("# most DEFICIT (count/expected smallest):")
    for p,g,c,e in srt[:5]:
        print(f"    p={p} g={g} count={c} exp={e:.1f} ratio={(c)/e:.3f}"
              + ("  [p=g^m+1 Fermat-type]" if p==g**m+1 else ""))
    print("# most SURPLUS (count/expected largest):")
    for p,g,c,e in srt[-5:]:
        print(f"    p={p} g={g} count={c} exp={e:.1f} ratio={(c)/e:.3f}")

if __name__=="__main__": main()
