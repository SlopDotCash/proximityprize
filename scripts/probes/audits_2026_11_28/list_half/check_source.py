import sys, random
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/probes_copy')
from fractions import Fraction as F
from probe_half_list_uniform_length import source
from probe_linear_contact_quotient import slots
def direct(w,h):
    tot=F(0)
    for k in range(h+1):
        j=0
        while True:
            t=w-F(j+k,2)
            if t<=0: break
            tot+=t; j+=1
    return tot
random.seed(1)
bad=0
for _ in range(3000):
    w=F(random.randint(0,4000),random.randint(1,97))
    h=random.randint(0,40)
    if source(w,h)!=direct(w,h): bad+=1; print('mismatch',w,h,source(w,h),direct(w,h)); break
print('source mismatches:',bad)
# slots: count monomials X^i Y^j V^k, k<=cap, i + d j + (d-1)k < weight
def slots_direct(W,cap,d):
    c=0
    for k in range(cap+1):
        for j in range(0, W//d+2):
            room=W-d*j-(d-1)*k
            if room>0: c+=room
    return c
bad=0
for _ in range(2000):
    d=random.randint(2,30); W=random.randint(0,800); cap=random.randint(0,12)
    if slots(W,cap,d)!=slots_direct(W,cap,d): bad+=1; print('slots mismatch',W,cap,d); break
print('slots mismatches:',bad)
