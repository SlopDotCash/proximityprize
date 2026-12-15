
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from so_opt import *
from hdcore import blockBudget2, blockBudget_d, sourceBudget2
import time
# validate block sums
for (m,W,v) in [(107,45,146),(25,15,46),(20,17,69),(58,25,79)]:
    t0=time.time(); b = Blocks(2,m,W,v); t1=time.time()
    assert b.BLK[v] == blockBudget2(m,W,v), (m,W,v)
    print("d=2 block ok", m,W,v, b.BLK[v], f"{t1-t0:.2f}s")
for (m,W,v) in [(12,6,20),(9,8,15)]:
    b = Blocks(3,m,W,v)
    assert b.BLK[v] == blockBudget_d(3,m,W,v)
    print("d=3 block ok", m,W,v,b.BLK[v])
# reproduce SecondOrderAllWidthLists rate 1/2 profile at full scale (D = k as in tree, and D = k-1)
k = 2**29
m,W = 107,45
vmax = 160
b = Blocks(2,m,W,vmax)
for D in [k, k-1]:
    A,v = list_Amin(b, D, vmax)
    print(f"D={D-k:+d}: Amin={A} (in-tree A=2803*2^18={2803*2**18}), v={v}, e={n-A}")
    cb = list_bound_coarse(A,k,v,2); cs = list_bound_common(A,k,v,2)
    print(f"   coarse list bound 2^{float(cb).bit_length() if False else (cb.numerator//cb.denominator).bit_length()}, common-order 2^{(cs.numerator//cs.denominator).bit_length()}")
