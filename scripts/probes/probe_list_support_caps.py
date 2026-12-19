"""Pure integer checks for fixed supports of difference roots."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
n = 2**30
K = n//2 - 1
for a in (722283000, 722292558, 722350000):
    print("a", a, "minimum union of adjacent root sets", 3*a-n-K)
    for L, num, den, t in ((2,3,8,11),(2,49,128,48 if a == 722283000 else 47),(3,11,16,12),(3,5,8,3)):
        y = n*num//den
        X = L*t
        h = X*a-t*(n-y)
        q = h//y
        assert q>=t
        floor = (2*q+1)*h-q*(q+1)*y+t*t*(n-y)
        ceiling = X*(a+(L-1)*min(K,y)+(X-L)*K)
        if floor<=ceiling or (L==2 and y>=3*a-n-K):
            raise ValueError("failed")
        print("L",L,"Z",y,"exclude t",t,"q",q,"gap",floor-ceiling)
