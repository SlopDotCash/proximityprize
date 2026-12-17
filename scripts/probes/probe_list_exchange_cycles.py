#!/usr/bin/env python3
"""Rational checks for the exterior exchange bound on 254 BLS labels."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from random import Random

B = 154095187621958656428822154526901524485
PATH_CAP = 65_877_121_868_173_175_444


def require(x):
    if not x:
        raise ArithmeticError("exchange bound failed")


def shadow():
    def p(j):
        return F(comb(32, j), comb(256, j))

    q = F(comb(256, 32), 33*B)
    # Pair of marked parallelograms, counted by intersection size.
    n = 128*(comb(127, 2)+comb(128, 2))
    arithmetic = 127*256
    degrees = [
        n*n, 256*(n*4//256)**2,
        128*sum((126+d % 2+253+int(d == 128))**2 for d in range(1, 256)),
        9*(comb(256, 3)-arithmetic)+4*arithmetic, n+2*comb(128, 2)]
    for i in range(4, -1, -1):
        degrees[i] -= sum(comb(j, i)*degrees[j] for j in range(i+1, 5))
    require(degrees == [4000500032256, 257051966976, 4639332096, 16386048, 2080768])

    def mean_bound(j, mu, second, upper):
        delta = upper*F(33-j, 33)-mu
        require(delta > 0 and delta**2 > (q-1)*(second-mu**2))

    mean_bound(4, n*p(4), sum(degrees[i]*p(8-i) for i in range(5)), F(5431, 10))
    mean_bound(2, 128*p(2), 128*p(2)+128*127*p(4), F(63, 10))
    require(528**3 > F(3019, 10)**2*(528+2*F(5431, 10)))


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def add(a, b):
    return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def largest():
    a, d = [1], [0]
    for _ in range(7):
        aa, dd = mul(a, a), mul(d, d)
        a, d = add(mul([1, 0, 1], aa), mul([0, 2], dd)), add(
            mul([1, 0, 1], dd), mul([0, 2], aa))
    counts = mul([1, 1], a)
    require(len(counts) == 256 and sum(counts) == 2**191)

    def coefficient(i, m):
        l = m-33
        z = min(F(1), F(33, l))
        excess = F(l*(l-8)-19*11, 2)
        return (excess * 2**22 * z**(i-33) * (36-i) / (36-m*z/(1+z))
                / comb(m-i, 34-i))

    main = sum(counts[i]*comb(255-i, 34-i)*max(
        coefficient(i, m) for m in range(53, 92)) for i in range(0, 35, 2))
    johnson = 254*(92-33)//(92*92-254*33)
    require(johnson == 182)
    tail = johnson * 2**22 * PATH_CAP * comb(221, 2)
    require(main+tail < 31*B)
    print("Excess from a largest class / B below 31")


@lru_cache(None)
def column(a):
    j = min(a % 256, -a % 256)
    require(j != 0)
    if j == 128:
        return 0
    if j % 2:
        return 1 << ((j-1)//2)
    return column(j//2) ^ column(128-j//2)


def partition(values):
    # The rejected occurrences remain available for a second independent set.
    pivots, rest = {}, []
    for x in values:
        v = x
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
        else:
            rest.append(x)
    return len(pivots), rest


def two_anchors():
    total = 0
    for d, target in zip([1, 2, 4, 8, 16, 32], [126, 122, 121, 121, 120, 112]):
        values = [column(i) ^ column(i-d) for i in range(1, 256)
                  if i != d and i < (d-i) % 256]
        # The shuffle only locates witnesses. The rank checks certify each one.
        for seed in range(100):
            v = values.copy()
            Random(seed).shuffle(v)
            r, residual = partition(v)
            s, _ = partition(residual)
            if r+s >= target:
                break
        require(r+s >= target)
        q = 2*target
        z = F(1057, 10000)
        power = (1+6*z*z+z**4)**q * (1+z)**(4*(254-q))
        price = max(F(comb(34, i), comb(254, i))/z**i for i in range(35))
        upper = next(u for u in range(1, 3000) if u**4 >= power*price**4)
        print(f"Gap {d}, two ranks {r}+{s}, mean kernel at most {upper}")
        total += upper*(16384//d)
    require(total <= 12_241_408)
    return F(total*comb(254, 34), B)


def levels():
    scale = two_anchors()

    def cost(l):
        e = comb(l, 2)-6*(l//4)-comb(l % 4, 2)
        return F(l*comb(34, min(l, 17))*e, 34)

    extra = sum(max(F(l*(l-8), 2)-2*(i-1)*60*cost(l)/scale
                    for l in range(221//i+1)) for i in range(2, 222))
    upper = F(221*7+19*11, 2)+31+extra+60
    print("Mean equal-level pairs below", int(upper)+1)
    require(upper < 1037)


def joint(a, b):
    """Count the two induced matchings on all 32-sets, scanning components."""
    adj = [{} for _ in range(256)]
    for endpoint_sum, mark in [(a, 32), (b, 1)]:
        for i in range(256):
            j = (endpoint_sum-i) % 256
            if i != j:
                adj[i][j] = mark
    # Low bits store 32*t_a + t_b. Each multiplicity is at most 16.
    # The remaining digits store the size and a flag for cycle closure.
    unit, flag = 1024, 65536
    seen = set()
    states = {0: 1}
    # Start paths at an endpoint, then handle remaining cycles.
    for start in sorted(range(256), key=lambda i: len(adj[i])):
        if start in seen:
            continue
        seen.add(start)
        cycle = len(adj[start]) == 2
        off = {k+flag: v for k, v in states.items()} if cycle else states
        on = {k+unit: v for k, v in states.items() if k < 32*unit}
        x = start
        while True:
            y = next((v for v in adj[x] if v not in seen), None)
            if y is None:
                break
            seen.add(y)
            mark = adj[x][y]
            skip = off.copy()
            take = {k+unit: v for k, v in off.items() if k % flag < 32*unit}
            for k, number in on.items():
                skip[k] = skip.get(k, 0)+number
                if k % flag < 32*unit:
                    idx = k+unit+mark
                    take[idx] = take.get(idx, 0)+number
            off, on = skip, take
            x = y
        states = Counter()
        for k, number in off.items():
            states[k % flag] += number
        for k, number in on.items():
            mark = adj[x][start] if cycle and k < flag else 0
            states[k % flag+mark] += number
    out = {divmod(k % unit, 32): v for k, v in states.items() if k >= 32*unit}
    require(len(seen) == 256 and sum(out.values()) == comb(256, 32))
    return out


def shadow_tables():
    n = comb(256, 32)
    pairs = Counter()
    for a in [0, 1]:
        for d in [1, 2, 4, 8, 16, 32, 64, 128]:
            for key, value in joint(a, a+d).items():
                pairs[key] += value*128*(128//d)
    # The marginal over the first matching is counted 255 times.
    freq = []
    for t in range(17):
        count, rem = divmod(sum(pairs[t, s] for s in range(17)), 255)
        require(rem == 0)
        freq.append(count)
        pairs[t, t] += count
    require(sum(freq) == 256*n and sum(pairs.values()) == 256**2*n)
    require(all(pairs[t, s] == pairs[s, t] for t, s in list(pairs)))
    return n, freq, pairs


def shadow_price(c2, b, n, freq, pairs):

    def h(t):
        return min(c2/j+(j-1)*min(b, F(1, t)) for j in range(1, 112))

    g = [F(0)]
    for t in range(1, 17):
        g.append((33*t*h(t)-2*t*g[-1])/(33-2*t))
    mu = sum(g[i]*x for i, x in enumerate(freq))/n
    var = sum(g[t]*g[s]*x for (t, s), x in pairs.items())/n-mu*mu
    return mu, var, h(1)


def nonlinear_shadow():
    n, freq, pairs = shadow_tables()
    c2, b = F(34, 5)**2, F(7, 20)
    mu, var, h1 = shadow_price(c2, b, n, freq, pairs)
    require(mu > F(3837504, 1000) and 0 <= var < F(691235, 1000))
    require(var*(F(n, 33*B)-1) < F(85007, 1000)**2)
    anti = 4 + F(comb(127, 4)*comb(246, 24), 5*25*B)
    require(anti < F(4655, 1000))
    price = mu-F(85007, 1000)-anti*h1-c2*F(41504, 1000)
    require(price > F(179732, 100))
    ordinary = (price-1037)/b
    simple = ordinary/2+1037
    print("Mean ordinary labelled edges above", int(ordinary))
    print("Mean simple edges including product gains above", int(simple))
    require(ordinary > 2172 and simple > 2123)
    cells = F(comb(254, 31)*comb(223, 2), B)
    shared = 526*2123-14*1037-cells
    require(shared > 74844 and 526*54 > 1225)
    comparisons = (54*shared-1225*2123)/2
    print("Mean distinct-partner comparisons above", int(comparisons))
    require(comparisons > 720000)


def finish():
    require(comb(254, 31) < F(41504, 1000)*B)
    lower = F(3019-63, 10)**2/F(41504, 1000)-256-1040
    print("Mean ordinary exchanges above", int(lower))
    require(lower > 809)
    # A graph of girth > 6 has mean degree below 6.8.
    require(F(68, 10)*F(58, 10)**2 > 220)
    require(221*F(68, 10)/2 < 752)
    require(6*(3*8+3*6) < 272)


if __name__ == "__main__":
    shadow()
    largest()
    levels()
    finish()
    nonlinear_shadow()
