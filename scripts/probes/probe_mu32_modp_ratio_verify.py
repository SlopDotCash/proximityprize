import re
import sys
if len(sys.argv)!=5:
    sys.exit("usage: probe_mu32_modp_ratio_verify.py P N (cycle|pencil) FILE")
if not all(a.isascii() and a.isdigit() for a in sys.argv[1:3]):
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
# probe_mu32_modp_ratio_search.cpp emits labelled masks. Older hand-written
# fixtures use three 0x-prefixed masks. Both have exactly the order T, A, C.
labelled = re.compile(r"HIT\s+T=([\da-fA-F]+)\s+A=([\da-fA-F]+)\s+C=([\da-fA-F]+)", re.ASCII)
legacy = re.compile(r"HIT" + r"\s+0[xX]([\da-fA-F]+)" * 3, re.ASCII)
footer = re.compile(r"DONE N=(\d+) \|T\|=(\d+) size=(\d+) T-orbits=(\d+) hits=(\d+)", re.ASCII)
nh=0; good=[]
try:
    with open(path, encoding="utf-8") as source:
        lines=source.read().splitlines()
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read hit file {path}: {error}")
shapes = set()
done = False
for line in lines:
    line = line.strip()
    if not line:
        continue
    if done:
        sys.exit(f"{path}: data after DONE footer")
    if line.startswith("DONE"):
        match = footer.fullmatch(line)
        if not match:
            sys.exit(f"{path}: malformed DONE footer")
        try:
            domain, tsize, size, orbits, hits = map(int, match.groups())
        except ValueError:
            sys.exit(f"{path}: malformed DONE counts")
        if domain != N or orbits < 1 or hits != nh or shapes != {(tsize, size)}:
            sys.exit(f"{path}: DONE footer does not match the domain or HIT rows")
        done = True
        continue
    match = labelled.fullmatch(line) or legacy.fullmatch(line)
    if not match:
        sys.exit(f"malformed HIT line: {line}")
    masks = [int(x, 16) for x in match.groups()]
    if not all(0 < m < (1 << N) for m in masks):
        sys.exit(f"HIT masks must be nonempty and use only bits below N={N}: {line}")
    t, a, c = masks
    if t & (a | c) or a & c:
        sys.exit(f"HIT masks must be disjoint: {line}")
    T,A,C=[bits(m) for m in masks]
    if len(A) != len(C) or (mode == "pencil" and len(T) != len(A)):
        sys.exit(f"HIT masks have inconsistent sizes for {mode}: {line}")
    nh += 1
    shapes.add((len(T), len(A)))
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
