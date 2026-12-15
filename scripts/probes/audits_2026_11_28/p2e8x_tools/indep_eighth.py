import argparse as _argparse
_argparse.ArgumentParser(description="Independent exact recomputation of the P2 rate-1/8 safety arithmetic at e = 671088639.", allow_abbrev=False).parse_args()
# Independent exact recomputation of the P2 rate-1/8 safety arithmetic at e = 671088639.
n = 2**30; k = n//8; d = k-1; B = 2*n
e = 671088639; t = n-e
def P(D): return 1 + e//D
L = 81920
print("t", t, "d", d, "t^2>nd", t*t > n*d, "t^2-nd", t*t-n*d)
print("P(1..8)", [P(D) for D in range(1,9)], "P(8192)", P(8192), "P(8191)", P(8191))
C = t-8191
print("C", C, "4t-n-4d", 4*t-n-4*d)
print("2P1+2P2", 2*P(1)+2*P(2), "3P1+P6", 3*P(1)+P(6), "3P1+P5", 3*P(1)+P(5), "B", B)
# saturated quartet
A15 = 15*k; quart = 15*k + (3*k+6)//4
print("k", k, "15k", A15, "quartet bound", quart, "sanity (63k+6)//4", (63*k+6)//4)
# collinear triple in exceptional profile
print("C-2d", C-2*d, "3P1+P5-(C-2d)", 3*P(1)+P(5)-(C-2*d))
# five-head tests
print("15C>3n+20d", 15*C > 3*n+20*d, 15*C-(3*n+20*d), "13C>3n+13d", 13*C > 3*n+13*d)
U4 = 4*C-6*d
print("U4", U4, "4n-3U4+P3", 4*n-3*U4+P(3), "1+4(n-U4)+P1", 1+4*(n-U4)+P(1))
print("2P1+P2+2P3", 2*P(1)+P(2)+2*P(3))
for z in (1,2):
    print("z",z, 2*P(1)-(C-2*d)+P(z)+2*P(8-z))
# collinear j >= 4 union bound
for j in range(4, 17):
    den = C+(j-1)*d
    U = -(-j*C*C//den)
    print("j",j,"U>=",U,"min(jP1, jn-(j-1)U)=", min(j*P(1), j*n-(j-1)*U))
# identity-site test
m = 128
print("identity test", t - (m*n)//L - 3*((m*n)//(L-m)) > d, t - (m*n)//L - 3*((m*n)//(L-m)))
print("resultant bound 335*26+16*128 =", 335*26+16*128, "< L", 335*26+16*128 < L)
# D' cap
def cap(b, m, W):
    BX = (2*b-2)*m - b*(b-1) + 1
    BZ = (2*b-2)*W - b*(b-1)*d + 1
    Cp = 2*BX*BZ + b*(W*(m-b) + m*(W-b*d))
    return BX + (m*n*(2*t+n) + 2*Cp*(t+n))//(t*t-n*d)
W = 6*t-1-(16-12)*d
c12 = cap(12, 124, W)
print("worst part: W", W, "cap", c12, "total", 2125114027 + 335 + max(L, c12))

# Lean logDerivPrice (TwoSurfaceFactorAccounting / LogarithmicComponentCap) vs D' price, all (l,j,b)
def logDeriv(b, m, W):
    A = (2*b-2)*W - b*(b-1)*d
    G = (2*b-2)*m - b*(b-1)
    C0 = 2*A*G + 2*W*m
    return G + 2*b*m + (2*t*(G+m)*n + n*(2*C0 + m*n))//(t*t - n*d)
def dprice(l, j, b):
    W = 6*t - 1 - (l-b)*d
    m = 128 - j
    if b <= 1 or W < b*d or m < b: return L
    return max(L, cap(b, m, W))
worst = 0; viol = []
for l in range(17):
    for j in range(l+1):
        for b in range(2, l-j+1):
            W = 6*t - 1 - (l-b)*d; m = 128 - j
            if W < b*d or m < b: continue
            ld = max(L, logDeriv(b, m, W)); dp = dprice(l, j, b)
            if ld > dp: viol.append((l, j, b, ld, dp))
            worst = max(worst, ld)
print("logDeriv <= D' price everywhere:", not viol, "violations:", viol[:5])
print("logDeriv at worst part (l=16,j=4,b=12):", logDeriv(12, 124, 6*t-1-4*d), "vs D' cap", cap(12,124,6*t-1-4*d))
