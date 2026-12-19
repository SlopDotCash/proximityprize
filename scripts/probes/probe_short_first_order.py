#!/usr/bin/env python3
"""Replay first-order tilted RS profiles and the sign tests in short-first-order.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, isqrt

if __package__:
    from . import probe_symmetric_all as contact
else:
    import probe_symmetric_all as contact

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128
# Rate denominator, errors, m, derivative cap, regular and singular sample lengths,
# first error excluded by the first-order rank comparison, old short-product errors.
ROWS = [
    (2, 332938915, 8827, 2737, 118, 53, 332969544, 326520832),
    (4, 570341442, 8085, 3681, 175, 80, 570379882, 563929088),
    (8, 731117861, 7554, 4173, 248, 115, 731154483, 724664320),
    (16, 839518741, 7080, 4682, 346, 165, 839549999, 834723840),
]


def block_rank(m, h, t):
    """Local constraints at homogeneous degree t for a full block."""
    r = m-max(0, t-h)
    j = min(t, h, (r-1)//2)
    return max(0, j+1)*(r-j)


def interpolation(k, hits, m, h):
    d = k-1
    w = m*hits
    beta = (w-1)//(d-1)
    assert w-(d-1)*h > d*m and beta >= m+h-1
    source = rank = first_source = first_rank = 0
    for t in range(beta+1):
        width = w-d*t
        last = min(h, t)
        first = max(0, 1-width)
        row = max(0, last-first+1)*(2*width+first+last)//2
        cost = block_rank(m, h, t)
        source += row
        rank += cost
        first_source += t*row
        first_rank += t*cost
    assert source == contact.primary(w, h, d)
    assert rank == contact.contact(m, h)
    surplus = source - N*rank
    moment = first_source - N*first_rank
    assert surplus > 0
    height = max(beta, moment//surplus)
    assert height*surplus <= moment < (height+1)*surplus
    assert (height+1)*source-first_source > N*((height+1)*rank-first_rank)
    return beta, height, surplus


def stage(k, variables, height, degree, samples, errors, separation, near):
    """Solve the affine quotient inequality with integer arithmetic."""
    z0 = samples*(1+2*k*height) + near
    u = samples*(1+2*k*(degree-1))
    assert 0 < separation <= errors and u >= degree and z0 >= height

    def cells(z):
        return ((z+1)*comb(u+variables, variables)
                - (z-height+1)*comb(u-degree+variables, variables))

    base = cells(z0)
    step = cells(z0+1)-base
    assert step > 0 and cells(z0+13) == base+13*step
    num = (errors-separation)**samples
    den = errors**samples
    loss = step*num
    assert loss < den
    cap = (base*den-loss)//(den-loss)
    assert cap*(den-loss) <= base*den-loss < (cap+1)*(den-loss)
    assert cells(z0 + cap*num//den) <= cap
    return cap


def count(q, errors, m, h, regular, singular):
    k = N//q
    hits = N-errors
    beta, height, gap = interpolation(k, hits, m, h)
    g = isqrt(hits*(k-1)) + 1000
    assert k-1 < g <= hits and g*g > hits*(k-1)
    slopes = hits*(g-k+1)//(g*g-hits*(k-1))
    r = hits-g+1
    assert slopes >= 1 and P > max(k, 2*h*beta)
    main = stage(k, 2, height, beta, regular, errors, r, errors*slopes)
    H1, B1 = 2*h*height, 2*h*beta
    extra = stage(k, 1, H1, B1, singular, errors, r, errors*slopes)
    return main+extra+2*H1*B1, beta, height, gap


def barrier(q, errors):
    """Exact signs in the continuous majorant, including the square-root test."""
    rho = Fraction(N//q-2, N)
    delta = rho if q == 2 else Fraction(N//q-1, N)
    s = Fraction(N-errors, N)
    assert 0 < rho <= Fraction(1, 2)
    assert rho < s <= Fraction(7, 10) and s*s < rho
    cutoff = Fraction(2, 5) if q == 2 else Fraction(7, 10)
    assert s-1+cutoff*(1-rho) < 0
    if q == 2:
        assert s < (1+cutoff)*rho
    else:
        assert s > (1+cutoff)*delta
        z = s-rho*cutoff
        assert 0 < z and 2*z*z < rho and z/2+rho/8 < Fraction(1, 4)
    assert 0 <= (delta-rho)/(2*delta) <= Fraction(1, 100)
    assert rho**2/(12*delta)-rho/4+delta/8 <= 0
    x = min(Fraction(1, 2), 3*(delta-s*rho)/(2*(2*delta-rho**2)))
    if s*s/delta-1 + x*(1-s*rho/delta) - x*x*(2-rho**2/delta)/3 >= 0:
        return False
    if (s-rho/2)**2 <= delta/2:
        return True
    margin = Fraction(1, 24) + s/(4*rho) - s**3/(6*rho*delta)
    return margin > 0 and 72*rho**2*margin**2 > delta


def predecessor(q, cut):
    """A strict source surplus one error below the analytic obstruction."""
    m = 10**10
    h = {2: 3101020527, 4: 4553208515, 8: 5524746187, 16: 6613030655}[q]
    d = N//q-1
    w = m*(N-cut+1)
    assert w-(d-1)*h > d*m
    # Twice d times the sum of unrounded source parabolas.
    surplus = contact.smooth(w, h, d) - 2*d*N*contact.contact(m, h)
    beta, height = (w-1)//(d-1), 10**20
    assert (height+1)*surplus > beta*contact.smooth(w, h, d) > 0
    return surplus


def sanity():
    """Cross-check the rank, clipping and relaxation on small finite shapes."""
    for m in range(1, 15):
        for h in range(0, 2*m+1):
            for t in range(m+h+1):
                direct = sum(min(m-i, max(0, min(i, t)-max(0, t-h)+1)) for i in range(m))
                assert block_rank(m, h, t) == direct
            twice = sum(max(0, 2*(m-a-b), m-a) for a in range(m) for b in range(h+1))
            if 2*h <= m:
                assert 4*contact.contact(m, h)-2*twice <= h*(h+1)
            else:
                assert 24*twice >= 12*h*m*(m+1)+2*m**3+21*m**2+19*m
    for d in (3, 6):
        for m in range(1, 7):
            for w in (m*(d+1), m*(d+3), m*(2*d+1)):
                for h in range(0, min(10, w//(d-1)+1)):
                    blocks = {}
                    charged = 0
                    for b in range(h+1):
                        for a in range((w-(d-1)*b-1)//d+1):
                            width = w-d*a-(d-1)*b
                            charged += min(width, max(0, m-a-b, (m-a+1)//2))
                            for i in range(a, min(m, a+width)):
                                key = (i, a+b)
                                blocks[key] = blocks.get(key, 0) + 1
                    assert charged == sum(min(m-i, size) for (i, t), size in blocks.items())


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    sanity()
    for q, e, m, h, a, b, cut, old in ROWS:
        total, beta, H, gap = count(q, e, m, h, a, b)
        next_total = count(q, e+1, m, h, a, b)[0]
        assert total <= BUDGET < next_total
        assert old < e < cut and barrier(q, cut) and not barrier(q, cut-1)
        print(f"1/{q} safe {e:,} (+{e-old:,}), beta={beta:,}, H={H:,}, raw gap={gap:,}")
        print(f"  counts {total} <= {BUDGET} < {next_total}")
        print(f"  rank barrier at {cut:,}, remaining interval {cut-e-1:,} errors")
        print(f"  predecessor scaled source surplus at least {predecessor(q, cut)}")
