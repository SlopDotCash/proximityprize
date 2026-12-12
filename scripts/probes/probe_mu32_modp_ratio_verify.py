import sys
if len(sys.argv)!=5:
    sys.exit("usage: probe_mu32_modp_ratio_verify.py P N (cycle|pencil) FILE")
try:
    p=int(sys.argv[1]); N=int(sys.argv[2])
except ValueError:
    sys.exit("usage: probe_mu32_modp_ratio_verify.py P N (cycle|pencil) FILE")
mode=sys.argv[3]; path=sys.argv[4]
def _is_prime(p):
    if p<2: return False
    small=(2,3,5,7,11,13,17,19,23,29,31,37)
    for q in small:
        if p%q==0: return p==q
    d,s=p-1,0
    while d%2==0: d//=2; s+=1
    for a in small:
        x=pow(a,d,p)
        if x in (1,p-1): continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1: break
        else: return False
    return True
# The hits are masks over mu_N in F_p.  Without these checks a composite
# modulus or an N that does not divide p-1 verified hits over a repeated
# non-domain, and any mode other than "pencil" (including a typo) silently
# skipped the collinearity check while being reported as exact solutions.
if mode not in ("cycle","pencil"):
    sys.exit("mode must be cycle or pencil")
if not _is_prime(p):
    sys.exit("p must be prime")
if N<2 or N%2:
    sys.exit("N must be even and at least 2")
if (p-1)%N:
    sys.exit("N must divide p-1")
c=2
while pow(c,(p-1)//2,p)!=p-1: c+=1
zeta=pow(c,(p-1)//N,p); pts=[pow(zeta,i,p) for i in range(N)]
if len(set(pts))!=N:
    sys.exit("the nonresidue power does not yield a primitive N-th root of unity")
def ev(S,x):
    a=1
    for s in S: a=a*(x-pts[s])%p
    return a
def poly(S):
    co=[1]
    for s in S:
        n=[0]*(len(co)+1)
        for i,a in enumerate(co):
            n[i+1]=(n[i+1]+a)%p; n[i]=(n[i]-a*pts[s])%p
        co=n
    return co
def collinear(a,b,c):
    u=[(x-y)%p for x,y in zip(a,b)]; v=[(x-y)%p for x,y in zip(c,b)]
    i=next((i for i,x in enumerate(u) if x),None)
    if i is None or v[i]==0: return False
    f=v[i]*pow(u[i],p-2,p)%p
    return all((x*f-y)%p==0 for x,y in zip(u,v))
bits=lambda m:[i for i in range(N) if m>>i&1]
sym=lambda S: all((x+N//2)%N in S for x in S)
nh=0; good=[]
try:
    lines=open(path).read().splitlines()
except OSError as error:
    sys.exit(f"cannot read hit file {path}: {error}")
for line in lines:
    if not line.startswith("HIT"): continue
    nh+=1
    f=line.split()
    try:
        if not all(x.startswith(("0x","0X")) for x in f[1:4]): raise ValueError
        masks=[int(x,16) for x in f[1:4]]
    except ValueError:
        sys.exit(f"malformed HIT line: {line.strip()}")
    if len(f)!=4 or len(masks)!=3 or not all(0<=m<(1<<N) for m in masks):
        sys.exit(f"HIT masks must use only bits below N={N}: {line.strip()}")
    T,A,C=[bits(m) for m in masks]
    r=[ev(A,pts[t])*pow(ev(C,pts[t]),p-2,p)%p for t in T]
    if len(set(r))!=1: continue
    if mode=="pencil" and not collinear(poly(A),poly(T),poly(C)): continue
    good.append((T,A,C))
if not nh:
    # Verifying no hits at all is not an exact-solutions result.
    sys.exit(f"{path}: no HIT lines found")
print(f"{path}: fingerprint hits {nh}, exact {mode} solutions {len(good)}")
print("all A and C antipodally symmetric:", all(sym(set(A)) and sym(set(C)) for _,A,C in good))
for g in good[:40]: print(" ",g)
