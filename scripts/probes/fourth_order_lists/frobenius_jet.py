"""Exact arithmetic for the compressed interpolation list bounds at n=2^30.

Run python3 scripts/probes/fourth_order_lists/frobenius_jet.py.
Each rate has a pair of profiles, for BLS then the prime floor 2^255.
See docs/research/proximity-gap/frobenius-jet-lists.md for the proof.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: frobenius_jet.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction
from math import prod

if __package__:
    from . import tilted_hilbert_slices as hilbert_slices
    from .repeated_derivatives import N, BLS
else:
    import tilted_hilbert_slices as hilbert_slices
    from repeated_derivatives import N, BLS

# denominator, m, W, v, h, b, A, strict cutoff, rank, source, cap, extra bound
PROFILES = (
    (2, 94500, 56388, 126632, 220, 45, 725869890, 68553124761386,
     12133005089959553464773, 13027715015894464701550736775122, 15338, 134542),
    (2, 94500, 56388, 126840, 215, 45, 725858817, 68553025788626,
     12133422229054681773644, 13028162915587558200681386367626, 15338, 134542),
    (4, 78940, 64391, 140584, 185, 43, 479063278, 37778288956918,
     10964304352765010305647, 11772832154629257452254609550224, 16652, 155826),
    (4, 78940, 64391, 140272, 180, 43, 479051397, 37778406394744,
     10964221274246105785781, 11772742949749135721930382969370, 16652, 155826),
    (8, 68000, 68898, 160104, 151, 49, 316426160, 21489465352244,
     8624875652614985811393, 9260889715012158388876482755909, 17142, 162599),
    (8, 68000, 68898, 160104, 147, 49, 316415418, 21489465352244,
     8624875652614985811393, 9260889715012158388876482755909, 17142, 162599),
    (16, 60100, 73388, 187120, 124, 60, 210073030, 12607661533910,
     7362291698009553548756, 7905200516641545806669313697569, 17496, 171728),
    (16, 60100, 73388, 187752, 121, 60, 210063896, 12607542583103,
     7362291698009553548756, 7905200516641750187392633386415, 17496, 171728),
)


def charges(den, A, v, W, h, b, *, pinned=False):
    """The four lines of (1). The compression uses l=h+1."""
    k = N // den
    assert den in (2, 4, 8, 16) and 5 <= k < A <= N
    P1, P2, P3 = [prod(Fraction(N-k+i, A-k+i) for i in range(1, j+1))
                  for j in (1, 2, 3)]
    if pinned:
        P1, P2, P3 = [Fraction(N, A)**j for j in (1, 2, 3)]
    l, u = h+1, 10
    M = prod(u+i*b for i in range(4))
    w = u+3*b
    J = u*v+b*W
    Jr = u*(v//l)+b*(W//l)
    E = w+k*(b+Jr-w)
    v0, W0 = (4*v)//l, (4*W)//l
    U = u*v0+b*W0
    assert v0 >= 1 and J >= U >= Jr >= w
    if pinned:
        assert b >= u and v0 >= 2
    D = w+k*(b+2*(U-w))
    D0 = 1+2*k*(v0-1)
    return (Jr*E**2*(E+3*k*(Jr+b))*P3/M,
            U*J*D**2*P2/M,
            U**2*(D**2*P2+U*D*P1+U**2)/M,
            v0*D0**2*P2+v0**2*D0*P1+v0**3+v0*(v0+1)*D0*P1)


def verify(profile, budget, counts, *, pinned=False):
    den, m, W, v, h, b, A, L, rank, source, c, extra = profile
    D = N//den-1
    assert 0 < h < m and W >= 3 and L + h*(A-D) <= m*A and D*v < L
    assert max(N, 4*v, 2*W+v+1, (h+1)*max(v, W), 10+3*b) < budget*2**128
    s0, s1, upper = counts(m, W, v, c, extra)
    assert L*s0-D*s1 == source and upper == rank
    assert N*rank < source
    regular, residual, singular, lower = charges(den, A, v, W, h, b, pinned=pinned)
    cost = regular+residual+singular+lower
    assert cost <= budget
    if pinned:
        assert sum(charges(den, A, v, W, h, b)) > budget
    # Negative control. The old regular and singular terms together exceed the budget.
    J = 10*v+b*W
    M = prod(10+i*b for i in range(4))
    B = 10+3*b+(D+1)*(b+2*(J-10-3*b))
    P2 = prod(Fraction(N-D-1+i, A-D-1+i) for i in (1, 2))
    assert J**2*B**2*P2 + regular*M > budget*M
    print('rate 1/'+str(den), 'safe', N-A, 'h', h, 'surplus', source-N*rank,
          'cap', -(-cost.numerator//cost.denominator), 'budget', budget, flush=True)


if __name__ == '__main__':
    hilbert_slices.small_control()
    for i, profile in enumerate(PROFILES):
        verify(profile, BLS if i % 2 == 0 else 2**127, hilbert_slices.counts)
