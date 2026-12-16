"""The order-three equation cuts every exceptional order-four factor.

Use Python 3. See cross-order-lists.md. Both large rank estimates are
recomputed from their support data. All comparisons use integers.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: cross_order.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction
from math import prod

if __package__:
    from . import codimension_two as fourth
    from . import tilted_hilbert_slices as third
else:
    import codimension_two as fourth
    import tilted_hilbert_slices as third

N, BLS = fourth.N, fourth.BLS

# den, m, W, v, cap, tilt, A, L, rank, source, jet monomial count, order-4 multiplicity
PROFILES = (
    (2, 136080, 81199, 182639, 22087, 193740, 725427625, 98716191202318,
     75122175534731974880364, 80661821781512774616543764719361,
     2015063966911618164, 47),
    (4, 221032, 180295, 393631, 46626, 436313, 478566241, 105778453378757,
     1886764475337013395874756, 2025897929206795011067332309004278,
     47996026721942040474, 66),
    (8, 204000, 206694, 480310, 51426, 487797, 316018007, 64467673425545,
     2095566829204016278055239, 2250097749503487074711291405798187,
     86261144315895925445, 92),
    (16, 180300, 220164, 563546, 52488, 515184, 209772898, 37822053507337,
     1788795705108400107944353, 1920704763166495928260333996601239,
     122896362821455460764, 92),
)


def charge(den, A, W, v, l, b, W3, v3):
    k = N//den
    J = 10*v+b*W
    w = 10+4*b
    U = (2*J+l-1)//l
    V = 2*v//l
    M = prod(10+i*b for i in range(5))
    E = w+k*(b+U)
    D = w+k*(b+2*J)
    R = w+k*(b+2*U)
    C = E**2*(E+3*k*(U+b))
    z = (J**3*(D**2+J*D+J**2) + U**2*(C+U*(R**2+U*R+U**2))
         + w*(U*C+V*U**2*R**2)+M*V*(V+1)*(2*k*V)**2)
    j = 10*(v//l)+b*(W//l)
    jp = 10*v3+b*W3
    assert j >= w and b >= 10 and V >= 2
    e = j-10-3*b
    cross = j*jp*e**2*(e+3*(j+b))
    return Fraction(2*z+k**3*cross, M)*Fraction(N, A)**3


def verify(profile, base):
    den, m3, W3, v3, c, tilt, A, L3, rank3, source3, size, l = profile
    den4, m, W, v, _, b, _, L, rank, source = base
    assert den == den4 and N % den == 0
    k, D = N//den, N//den-1
    assert 6 <= k < A < N and 4 <= l <= m and l**3 <= 108*(l-3)**2
    assert l*(10*v+b*W) < BLS and max(2*W3+v3+1, N, 4*v3) < BLS
    assert D*v < L and L+(l-1)*(A-D) <= m*A and D*v3 < L3 <= m3*A
    # Same full support, different required agreement and multiplicity.
    actual = upper = 0
    for t, (count, r) in enumerate(fourth.layers(m, W, v)):
        actual += count*(L-D*t)
        upper += r
    assert (actual, upper) == (source, rank) and N*rank+L < source
    z, moment, r3 = third.counts(m3, W3, v3, c, tilt)
    assert (z, L3*z-D*moment, r3) == (size, source3, rank3)
    assert N*rank3 < source3
    total = charge(den, A, W, v, l, b, W3, v3)
    off, _ = fourth.cost(den, A, W, v, l, b, pinned=True)
    assert 2*off < total < BLS
    assert source3 - size*max(0, L3-(A-1)*m3) <= N*rank3
    print('1/'+str(den), 'safe', N-A, 'l', l, 'surpluses',
          source-N*rank, source3-N*rank3, 'cap',
          -(-total.numerator//total.denominator), 'budget', BLS, flush=True)


if __name__ == '__main__':
    assert len(PROFILES) == len(fourth.PROFILES) == 4
    for p, q in zip(PROFILES, fourth.PROFILES):
        verify(p, q)
