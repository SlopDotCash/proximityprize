
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_block_rank.py")

# Block-sum derivation of the local rank: blocks (b,a) with b=i+j < r, a=j+k;
# columns k in [max(0,a-b), min(h,a)], rows l in [0, min(r-b-1, a)];
# rank(block) = min(#cols, #rows) (Pascal/Vandermonde, valid for p > h).
import sys
sys.path.insert(0,'/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit')
from check_local_rank import verifier_rank, brute_rank
def summin(K,R):
    if K<=0: return 0
    if K<=R: return K*(K+1)//2
    return R*(R+1)//2+(K-R)*R
def block_rank_slow(r,h):
    tot=0
    for b in range(r):
        for a in range(0,b+h+1):
            klo=max(0,a-b); khi=min(h,a)
            if khi<klo: continue
            tot+=min(khi-klo+1, r-b, a+1)
    return tot
def block_rank(r,h):
    tot=0
    for b in range(r):
        R=r-b; m=min(h,b)+1
        tot+=summin(m,R)+abs(h-b)*min(m,R)+summin(m-1,R)
    return tot
ok=all(block_rank(r,h)==brute_rank(r,h)==block_rank_slow(r,h) for r in range(1,13) for h in range(0,6))
print('block formula == brute force (r<13,h<6):', ok)
ok2=all(block_rank(r,h)==block_rank_slow(r,h) for r in range(1,60,3) for h in range(0,80,7))
print('fast block sum == slow block sum (r<60,h<80):', ok2)
cases=[(15,3),(16,4),(14,3),(13,3),(2000,300),(2000,297),(2000,299),(2008,300),(1992,299)]
cases+=[(20000,20000*j//100) for j in range(1,100)]+[(20000,10100),(20000,10099),(19996,10099),(19995,10099)]
cases+=[(6000,h) for h in range(300,6000,300)]+[(10000,h) for h in (1500,2000,2500,3000,3500,4000,5500)]
bad=[(r,h) for r,h in cases if block_rank(r,h)!=verifier_rank(r,h)]
print('production cases mismatching:', bad if bad else 'none', 'of', len(cases))
