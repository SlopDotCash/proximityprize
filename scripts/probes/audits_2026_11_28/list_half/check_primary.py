
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_primary.py")

import sys
sys.path.insert(0,'/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit')
from fractions import Fraction as F
from check_local_rank import note_formula
def S(w,h):
    tot=F(0)
    for k in range(h+1):
        j=0
        while True:
            t=w-F(j+k,2)
            if t<=0: break
            tot+=t; j+=1
    return tot
for s,r,h in [(F(4391,6250),15,3),(F(703,1000),14,3),(F(88,125),13,3)]:
    print(s, r, h, 'S(rs,h)=',float(S(r*s,h)),'C=',note_formula(r,h),'surplus',float(S(r*s,h)-note_formula(r,h)), 'b0=',int(2*r*s))
# P2 primary in unnormalized weights: slots(16t,4,d) - n*C(16,4)
n=2**30; d=n//2-1; t=-(-701*n//1000)
def slots(W,cap,d):
    tot=0
    for k in range(cap+1):
        room=W-(d-1)*k
        if room<=0: break
        hgt=(room+d-1)//d
        tot+=hgt*room-d*hgt*(hgt-1)//2
    return tot
print('P2 t',t,'n-t',n-t,'primary surplus',slots(16*t,4,d)-n*note_formula(16,4),'deg',(16*t-1)//(d-1))
