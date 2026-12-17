
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: indep_p1_rank.py")
from fractions import Fraction as F
n = 2**30; d = n//8 - 1; R = F(d, n)
s = F(273, 800); t = -((-273*n)//800)
print('t', t, 'errors', n - t, 't >= s n', t >= s*n)
M = n - 1000
for b, J, a, c in ((5, F(395,1000), F(288,1000), F(845,100)), (6, F(162,1000), F(516,1000), F(405,100))):
    r = b - 1
    Fr = lambda u: 1 - (1 - u)**r
    # check F_r(q) <= a + c q^2 on [0,1] by checking min over q of a + c q^2 - F_r(q) on a fine grid + derivative argument
    # exact: g(q) = a + c q^2 - 1 + (1-q)^r ; verify g >= 0 via tangent certificate at q0 used by repo is separate; here sample
    worst = min(a + c*F(k,10000)**2 - Fr(F(k,10000)) for k in range(10001))
    eta = R + (1 + J)/M - s*s
    dim = n*(Fr(s) + a*J + c*eta + (F(r*(r-1),2)*(1+J) + r*J)/M) + r + 1
    rank = int(dim)  # floor of a positive rational
    nullity = M - rank
    m = (M - 1)//(nullity - 1)
    print('b', b, 'grid-min of a+cq^2-F_r', float(worst), '12ac>=r^2', 12*a*c >= r*r,
          'F_r\'(s)<=2cs', r*(1-s)**(r-1) <= 2*c*s, 'rank<=', rank, 'nullity>=', nullity, 'm<=', m,
          'split bound', 2*m + 5 + 72*m, 'riccati', t > F(n, M) + F(M-1, M-2)*d)
