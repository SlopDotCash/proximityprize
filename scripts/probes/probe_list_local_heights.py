#!/usr/bin/env python3
"""Uniform lifting of five-term chord products, and the rank comparison."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, perm, prod

from probe_list_uniform_anchor import BLS, BUDGET, SCALE, cosine
from probe_list_ratio_height import norm, poly


def check(test):
    if not test:
        raise ArithmeticError("local height certificate failed")


ODD = range(1, 128, 2)
SITES = [i for i in range(1, 256) if i != 128]
REPS = (1, 2, 4, 8, 16, 32, 64)
CHORD = [isqrt((2*SCALE-cosine(2*i)[0])*SCALE)+1 for i in range(256)]


def paired():
    for d in range(1, 6):
        worst = [0, 0]
        for i in REPS:
            for j in range(1, 128):
                m = min(i, j & -j)
                u = prod(CHORD[i*k % 256]**d + CHORD[j*k % 256]**d for k in ODD)
                h = (u*u + (1 << (d*m))-1) >> (d*m)
                t = int(i+j == 128 and i != j)
                worst[t] = max(worst[t], h)
        cutoff = BLS**2 * SCALE**(d*128)
        print("length", d, "normal and exceptional bits",
              *(x.bit_length() - 64*d*128 for x in worst))
        if d <= 4:
            check(max(worst) < cutoff)
        else:
            check(worst[0] <= worst[1] and worst[0]**3*worst[1]**2 < cutoff**5)


def possible(a, b):
    cost = min(sum(i & -i for i in t) for t in (a, b))
    upper = prod(prod(CHORD[i*k % 256] for i in a) +
                 prod(CHORD[i*k % 256] for i in b) for k in ODD)
    return upper**2 >= (BLS**2 << cost) * SCALE**(128*len(a))


@lru_cache(None)
def signed(i, a, t):
    return (i,)*(a-t) + (256-i,)*t


def concentrated():
    # Orient a >= b by swapping the two lists BEFORE normalizing.
    # Both complementary indices have the same dyadic valuation.
    seen = set()
    for i in REPS[:-1]:
        j = 128-i
        for a, b in ((5, 5), (5, 4), (5, 3), (4, 4)):
            for h in range(a+1):
                for k in range(b+1):
                    x = signed(i, a, h)
                    y = signed(j, b, k)
                    z = (sum(x)-sum(y)) % 256
                    if (a, b) == (5, 5):
                        if not z:
                            seen.add((x, y))
                    elif (a, b) == (5, 4):
                        if z in SITES:
                            seen.add((x, y+(z,)))
                    elif a == 5:
                        for s in SITES:
                            t = (z-s) % 256
                            if t in SITES and t >= s:
                                seen.add((x, y+(s, t)))
                    else:
                        for s in SITES:
                            t = (z+s) % 256
                            if t in SITES:
                                seen.add((x+(s,), y+(t,)))
    print("signed completions", len(seen), flush=True)
    count = survivors = maximum = 0
    for x, y in sorted(seen):
        check((sum(x)-sum(y)) % 256 == 0)
        if not possible(x, y):
            continue
        count += 1
        h = norm([a-b for a, b in zip(poly(x), poly(y))])
        if h == 0:
            continue
        h //= h & -h
        maximum = max(maximum, h.bit_length())
        if h >= BLS**2:
            survivors += 1
            r = isqrt(h)
            check(r*r == h and r < (BLS << 30))
            q = r % (1 << 30)
            check(q != 0 and (r % q or r//q < BLS))
    print("norms computed", count, "largest odd part in bits", maximum,
          "modulus tests", survivors)


def split_ranks():
    check(BLS > 2**254 and BUDGET == BLS >> 128)
    check(2*sum(Q(3, 2)**t for t in range(10)) > 224)
    check(1+Q(7, 2)*sum(Q(5, 2)**i for i in range(5)) > 222)
    check(528*218*(BUDGET-1) > 397*comb(254, 32))
    check(comb(33, 31) == 528)
    for n, ratio in ((254, 691), (255, 790), (256, 903)):
        m = n-32
        check(all((n-t)*comb(t, 31) >= 528*(m-1) for t in range(33, n)))
        check(all((n-t-3)*comb(t, 31) >= 528*(m-4) for t in range(33, n-3)))
        risk = sum(Q(perm(m, t)*32*31**(t-1), 2*t*(BLS-n+1)) for t in range(3, 20))
        check(risk < Q(1, 200000))
        cap = (Q(5*m, 4)+1)*comb(n, 32)/(528*(m-1))
        check(cap < Q(ratio, 1000)*BUDGET)
        check(comb(n, 33) > 3*256*2**128)
        check(comb(n, 32) > 2**128)
        print(n, "risk < 1/200000, cap <", ratio, "/ 1000 times budget")


if __name__ == "__main__":
    split_ranks()
    paired()
    concentrated()
