import sys
src = open('/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/l16/mine/indep_lower.py').read().split('# 2. site-adapted')[0]
exec(src)
sys.path.insert(0,'/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/l16/probes')
from probe_sixteenth_list_adaptive_quotient import rank
bad=0
for r in list(range(0,40))+[2999,3000,3001,6000]:
    for h in [0,1,2,3,4,5,7,10,50,149,150,600,1000,2849,3000,6000]:
        if C(r,h)!=rank(r,h): bad+=1; print('mismatch',r,h,C(r,h),rank(r,h))
print('my C vs repo rank mismatches:',bad)
