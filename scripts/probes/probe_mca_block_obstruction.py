"""Third-order block-enlargement obstruction at a production signed-minor corner."""
import argparse

def ramps(q, f, W):
    a = b = 0
    ans = [(0,0)]
    for k in range(1,W+1):
        lo = max((q+k+3)//4,(q+k+2-f)//3)
        a += lo
        b += lo*(lo-1)//2
        ans.append((a,b))
    return ans

def charge(H,V,W,L,q):
    assert H>=q+2*W and 2*q>=3*W
    N = total = 0
    for l in range(L+1):
        f = L-l
        bounds = ramps(q,f,W)
        for j in range((W-3*l)//2+1):
            for i in range(W-3*l-2*j+1):
                x = i+j+l
                e = W-i-2*j-3*l
                g = min(3*e,2*e+f,e+i+j,e+i+f,(6*e+3*i)//4,(4*e+2*i+f)//3)
                assert g<=W and q+1-g>=max((q+4)//4,(q+3-f)//3)
                n = V-x+1
                N += n*(H+1-x)-n*(n-1)//2
                # Sum lengths of [lo,hi), then sum s on those intervals.
                a,b = bounds[e]
                r = q-g
                c = e*r+e*(e+1)//2
                d = ((r+e+1)*(r+e)*(r+e-1)-(r+1)*r*(r-1))//6
                total += (H+1-x)*(c-a) - (d-b)
    return N,total

def main():
    for q in (332,333):
        n,u = charge(28000,436,158,36,q)
        m,v = charge(28000-781,436-19,158-5,36-1,q-14)
        assert n==1145677641286 and m==967931166993
        assert 332*(n-m) < 409*(n-m)-14*m < 333*(n-m)
        assert v<u
        print(q,u,v,v-u)

if __name__=='__main__':
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
