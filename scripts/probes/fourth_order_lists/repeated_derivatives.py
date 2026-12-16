"""Repeated-derivative interpolation profiles for the grand list challenge.

Run python3 scripts/probes/fourth_order_lists/repeated_derivatives.py.
All computations use unbounded integers or fractions. See
docs/research/proximity-gap/repeated-derivative-lists.md for the proof.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: repeated_derivatives.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction
from math import prod

N = 2**30
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513 // 2**128

# denominator, local order, weight cap, jet degree cap, partials, slope
PROFILES = (
    (2, 26835, 15732, 36083, 61, 45),
    (2, 30138, 17668, 40525, 67, 45),
    (4, 25275, 20353, 45123, 58, 43),
    (4, 28929, 23296, 51646, 65, 43),
    (8, 28134, 27387, 66441, 60, 49),
    (8, 29769, 28979, 70302, 62, 49),
    (16, 26490, 29787, 83353, 51, 60),
    (16, 27666, 31109, 87053, 52, 60),
)


def tables(limit):
    # F[j] counts partitions of weight < j into parts of size at most 3.
    F = [0] + [1]*limit
    for step in (1, 2, 3):
        for i in range(step, limit+1):
            F[i] += F[i-step]
    P = [0]
    for x in F:
        P.append(P[-1]+x)
    return F, P


def count(t, j, F):
    if j <= 0:
        return 0
    if j <= t+1:
        return F[j]
    u = j-t-1
    if u <= t+2:
        return F[j]-F[u]-F[u-1]-F[max(u-2, 0)]
    w = u-t-2
    return (F[j]-F[u]-F[u-1]-F[max(u-2, 0)]
            + F[w]+F[w-1]+F[max(w-2, 0)]-F[max(w-t-3, 0)])


def layer(t, W, m, F, P):
    H = count(t, W+1, F)
    if t >= m+W:
        return H, 0
    # Pick one split between row and column bounds. Optimality is unnecessary.
    lo, hi = t-m, W+1
    while hi > lo+1:
        y = (lo+hi)//2
        if count(t, m+y-t, F) - count(t, y-t, F) + count(t, y, F) > H:
            hi = y
        else:
            lo = y
    R = (count(t, m+hi-t, P) - count(t, hi-t, P)
         + (W+1-hi)*H - count(t, W+1, P) + count(t, hi, P))
    return H, R


def small_control():
    F, P = tables(100)
    for t in range(13):
        weights = [a+2*b+3*c for a in range(t+1)
                   for b in range(t-a+1) for c in range(t-a-b+1)]
        C = {j: sum(u < j for u in weights) for j in range(-32, 40)}
        for j in C:
            assert count(t, j, F) == C[j]
        for W in range(1, 15):
            for m in range(1, 13):
                H, R = layer(t, W, m, F, P)
                assert H == C[W+1]
                assert R >= sum(min(H-C[y], C[m+y-t]-C[y-t]) for y in range(t-m+1, W+1))


def verify(den, m, W, v, h, b, budget):
    k = N//den
    F, P = tables(m+W+2)
    hits = moment = rank = 0
    for t in range(v+1):
        a, r = layer(t, W, m, F, P)
        hits += a
        moment += t*a
        rank += r
    L = max((N*rank+(k-1)*moment)//hits+1, (k-1)*v+1)
    A = (L-h*(k-1)+m-h-1)//(m-h)
    assert 0 < h < m and 5 <= k < A <= N
    assert L <= m*A-h*(A-k+1)
    surplus = L*hits-(k-1)*moment-N*rank
    assert surplus > 0

    P1, P2, P3 = [prod(Fraction(N-k+i, A-k+i) for i in range(1, j+1))
                  for j in (1, 2, 3)]
    u = 10
    weights = [u+i*b for i in range(4)]
    M = prod(weights)
    J = u*v+b*W
    Jr = u*(v//(h+1))+b*(W//(h+1))
    assert J >= Jr >= weights[-1]
    E = weights[-1]+k*(b+Jr-weights[-1])
    D = weights[-1]+k*(b+2*(J-weights[-1]))
    D0 = 1+2*k*(v-1)
    regular = Jr*E**2*(E+3*k*(Jr+b))*P3/M
    singular = J**2*(D**2*P2+J*D*P1+J**2)/M
    lower = v*D0**2*P2+v**2*D0*P1+v**3+v*(v+1)*D0*P1
    total = regular+singular+lower
    print(den, 'A', A, 'safe', N-A, 'L', L, 'rank', rank, 'surplus', surplus,
          'cap', -(-total.numerator//total.denominator), 'budget', budget, flush=True)
    assert total <= budget


if __name__ == '__main__':
    small_control()
    for i, profile in enumerate(PROFILES):
        verify(*profile, BLS if i % 2 == 0 else 2**127)
