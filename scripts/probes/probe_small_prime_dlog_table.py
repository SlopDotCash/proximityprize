# Full discrete logarithms modulo p-1 of zeta^a - zeta^b for a small prime p = 1 mod N (exact additive keys).
import math
import os
import sys
if len(sys.argv)!=4:
    sys.exit("usage: probe_small_prime_dlog_table.py P N FILE")
if not all(a.isascii() and a.isdigit() for a in sys.argv[1:3]):
    sys.exit("usage: probe_small_prime_dlog_table.py P N FILE")
try:
    p=int(sys.argv[1]); N=int(sys.argv[2])
except ValueError:
    sys.exit("usage: probe_small_prime_dlog_table.py P N FILE")
# Refuse an unwritable output (or one naming this probe) before the
# table computation instead of trace-backing / overwriting the probe.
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
# The table is over mu_N in F_p.  The old assert let a negative N through
# ((p-1) % -16 == 0) and wrote a header-only table "-16 96" with exit 0,
# and it vanished under python -O, where a composite p wrote a partial
# table before dying.  Refuse before opening the output file.
if p<2 or any(p%q==0 for q in range(2,math.isqrt(p)+1)):
    sys.exit("p must be prime")
if N<2:
    sys.exit("N must be at least 2")
if (p-1)%N:
    sys.exit("N must divide p-1")
def order_ok(g):
    m=p-1; q=2
    while q*q<=m:
        if m%q==0:
            if pow(g,(p-1)//q,p)==1: return False
            while m%q==0: m//=q
        q+=1
    return m==1 or pow(g,(p-1)//m,p)!=1
g=2
while not order_ok(g): g+=1
log={}; v=1
for e in range(p-1): log[v]=e; v=v*g%p
zeta=pow(g,(p-1)//N,p); pts=[pow(zeta,i,p) for i in range(N)]
with open(out,"w") as f:
    f.write("%d %d\n"%(N,p-1))
    for a in range(N):
        f.write(" ".join(str(log[(pts[a]-pts[b])%p]) if a!=b else "0" for b in range(N))+"\n")
