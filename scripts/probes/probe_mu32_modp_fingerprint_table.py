# Additive 64-bit fingerprints of zeta^a - zeta^b in F_p^*: discrete log in the 2-Sylow subgroup, reduced mod 2^64.
# ell(xy) = ell(x) + ell(y) mod 2^64, so equal products have equal fingerprint sums (necessary condition in F_p).
import os
import sys
if len(sys.argv) != 4:
    sys.exit("usage: probe_mu32_modp_fingerprint_table.py P N OUTPUT")
if not all(a.isascii() and a.isdigit() for a in sys.argv[1:3]):
    sys.exit("usage: probe_mu32_modp_fingerprint_table.py P N OUTPUT")
try:
    p=int(sys.argv[1]); N=int(sys.argv[2])
except ValueError:
    sys.exit("usage: probe_mu32_modp_fingerprint_table.py P N OUTPUT")
# Refuse an unwritable output (or one naming this probe) before the
# fingerprint computation instead of trace-backing / overwriting it.
out=sys.argv[3]
parent = os.path.dirname(out) or "."
try:
    if not out or not os.path.isdir(parent):
        sys.exit(f"output file is not writable: {out!r}")
    if os.path.lexists(out):
        if os.path.islink(out) or not os.path.isfile(out) or os.stat(out).st_nlink > 1:
            sys.exit(f"output must be a regular file without aliases: {out!r}")
        if os.path.samefile(out, __file__):
            sys.exit("output file must not overwrite the probe")
        if not os.access(out, os.W_OK):
            sys.exit(f"output file is not writable: {out!r}")
    elif not os.access(parent, os.W_OK | os.X_OK):
        sys.exit(f"output directory is not writable: {parent!r}")
except OSError as error:
    sys.exit(f"cannot check output {out!r}: {error}")
if p < 3 or N < 2 or N % 2 != 0:
    sys.exit(f"P must be an odd prime and N an even integer >= 2, got P={p} N={N}")
def isprime(n):
    d=n-1; r=0
    while d%2==0: d//=2; r+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        if n%a==0: return n==a
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(r-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
if not isprime(p) or (p-1)%N!=0:
    sys.exit(f"P must be prime with N dividing P-1, got P={p} N={N}")
odd=p-1; e=0
while odd%2==0: odd//=2; e+=1
if e<24:  # named production primes have 2-adic valuation 36 and 30
    sys.exit(f"P-1 must have 2-adic valuation at least 24, got {e}")
c=2
while pow(c,(p-1)//2,p)!=p-1: c+=1
h=pow(c,odd,p)                      # order 2^e
zeta=pow(c,(p-1)//N,p)              # order N

hinv=pow(h,p-2,p)
def dlog2(x):                       # full log_h(x^odd) in Z/2^e
    y=pow(x,odd,p); k=0
    for i in range(e):
        # bit i: (y*h^-k)^(2^(e-1-i)) == -1 ?
        t=pow(y*pow(hinv,k,p)%p,1<<(e-1-i),p)
        if t==p-1: k|=1<<i
        elif t != 1:
            sys.exit("unexpected fingerprint projection")
    return k
pts=[pow(zeta,i,p) for i in range(N)]
if len(set(pts)) != N:
    sys.exit("the nonresidue power does not yield a primitive N-th root of unity")
with open(out,"w") as f:
    f.write("%d %d\n"%(N,e))
    for a in range(N):
        f.write(" ".join(str(dlog2((pts[a]-pts[b])%p) if a!=b else 0) for b in range(N))+"\n")
print("p bits",p.bit_length(),"2-adic valuation of p-1:",e,"zeta",zeta)
