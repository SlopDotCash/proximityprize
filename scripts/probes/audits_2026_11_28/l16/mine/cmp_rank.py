
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: cmp_rank.py")

import os, sys
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'indep_lower.py')).read().split('# 2. site-adapted')[0]
exec(src)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
from probe_sixteenth_list_adaptive_quotient import rank
bad=0
for r in list(range(0,40))+[2999,3000,3001,6000]:
    for h in [0,1,2,3,4,5,7,10,50,149,150,600,1000,2849,3000,6000]:
        if C(r,h)!=rank(r,h): bad+=1; print('mismatch',r,h,C(r,h),rank(r,h))
print('my C vs repo rank mismatches:',bad)
