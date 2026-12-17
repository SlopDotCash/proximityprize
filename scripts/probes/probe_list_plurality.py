#!/usr/bin/env python3
"""Prices for multiple locator evaluations and surplus agreements."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb as C, gcd, prod

from probe_list_compressed_chords import locator
from probe_list_coupled_directions import coupled, window_budget
from probe_list_uniform_anchor import BUDGET as B


def check(condition):
    if not condition:
        raise ArithmeticError("weighted agreement certificate failed")


def multiplicities():
    for c in range(33):
        for e in range(257-c):
            check(max(c+e-32, 0) <= C(e, 33-c))
    # Five changed labels give a prime number of poles.
    check(all(7 % n for n in range(2, 7)))


@lru_cache(None)
def price(n, j, s):
    """One D with s sites after adjoining their reflections about one query."""
    k = 31-j
    pairs = prod(C(n-2*i, 2) for i in range(j))
    b = (j-1)*(j+2)//2
    tuples = 256*locator(k, s)*pairs
    deletions = C(k+2, 2)-(15 if j == 2 else 0)
    extra = 0
    if j == 4:
        reducible = 85*256*locator(27, 1)+3*(C(n, 25)//338)
        extra = F(114*reducible, deletions)

    def independent(t):
        if j == 2:
            return t*max(0, t-2)
        return t*max(t-1, 0)*max(0, t-b)**(j-2)

    # Every linear charge used must hold on the full possible range.
    feasible = []
    for a in range(b, 115):
        slope = independent(a+1)-independent(a)
        intercept = slope*a-independent(a)
        check(slope > 0)
        feasible.append((F(intercept*C(n, k)+tuples, slope*deletions), slope, intercept))
    value, slope, intercept = min(feasible)
    check(all(slope*t <= intercept+independent(t) for t in range(115)))
    return min(value+extra, F(C(n, 32-j), 33-j))


def reflected(n, d, j):
    """Average over the j choices of pivot within each changed j-set."""
    if d < j:
        return 0
    costs = []
    for fixed in (0, 1):
        for pairs in range((d-1-fixed)//2+1):
            singles = d-1-fixed-2*pairs
            total, count = 0, 0
            for h in range(fixed+1):
                for a in range(min(pairs, (j-1-h)//2)+1):
                    for b in range(min(pairs-a, j-1-h-2*a)+1):
                        ways = C(pairs, a)*C(pairs-a, b)*2**b*C(singles, j-1-h-2*a-b)
                        count += ways
                        total += ways*price(n, j, 2*j-1-h-2*a)
            check(count == C(d-1, j-1))
            costs.append(total)
    return F(d, j)*max(costs)


@lru_cache(None)
def dirty(m, d):
    n = m-d
    one = d*256*locator(32, 1)
    changes = [reflected(n, d, j) for j in range(2, 6)]
    tail = sum(F(C(d, j)*C(n, 32-j), 33-j) for j in range(6, d+1))
    return [one]+changes+[tail]


def million(x):
    return -(-10**6*x//B)


def physical_example():
    # Over F_193 take 16 fibres of size 4. The two scalar polynomials
    # agree on five labels. Each gets three matching sites there.
    # On the other eleven fibres the two messages share the hits.
    # No fibre has four hits for either message.
    p, h, k = 193, 4, 6
    root = next(x for x in range(1, p) if pow(x, 64, p) == 1 and pow(x, 32, p) != 1)
    grid = [pow(root, i, p) for i in range(64)]
    labels = sorted({pow(x, h, p) for x in grid})
    check(len(labels) == 16)
    fibres = {y: [x for x in grid if pow(x, h, p) == y] for y in labels}
    zeros = [fibres[y][0] for y in labels[-3:]]
    hit_count = [0, 0]
    pluralities = []
    palette_hits = [0, 0]
    for i, y in enumerate(labels):
        f = [0, prod(y-a for a in labels[:k-1]) % p]
        pluralities.append(1 + int(f[0] == f[1]))
        per_label = [0, 0]
        palette = set()
        for index, x in enumerate(fibres[y]):
            a = prod(x-z for z in zeros) % p
            w = 1 if i < k-1 and index == 3 else a*f[index % 2] % p
            for j in range(2):
                per_label[j] += (a*f[j] % p == w)
            if a:
                palette.add(w*pow(a, -1, p) % p)
        for j in range(2):
            check(per_label[j] < h)
            hit_count[j] += per_label[j]
            palette_hits[j] += f[j] in palette
    check(min(hit_count) >= (k+2)*h and min(palette_hits) >= k+2)
    check(sum(pluralities)-min(pluralities) >= 2*(k+1))
    print("partial fibres", hit_count, "palette labels", palette_hits)


def inversions():
    # Cost of the pair deletions supported by inversion blocks for j >= 4.
    for m in (254, 255, 256):
        generic = sum(F(gcd(r+1, 256)*C(m, 32-r), 2**r*(33-2*r))
                      for r in range(2, 16))
        exact = []
        for d in range(m+1):
            n = m-d
            val = 0
            for r in range(2, 16):
                k = 31-2*r
                pairs = max(0, (n-k)//2)
                val += F(gcd(r+1, 256)*C(n, k)*C(d//2, r)*pairs, C(k+2, 2))
            exact.append(val)
        check(max(exact) <= generic)
        check(1000*max(exact) < 21*B)
        print("inversion", m, million(generic), million(max(exact)), exact.index(max(exact)))


def report():
    for m, cutoff in [(254, 20), (255, 19), (256, 18)]:
        for d in range(cutoff+2):
            prices = dirty(m, d)
            clean = (2**30+d)*locator(33, 1)
            if m == 256:
                weighted = sum(prices)+clean
                if d <= 19:
                    check(1000*weighted < 997*B)
                    if d <= 18:
                        check(1000*weighted < 844*B)
                clean += coupled(m-d, window_budget(m-d))
            total = sum(prices)+clean
            if d <= cutoff:
                check(1000*total < {254: 931, 255: 890, 256: 969}[m]*B)
            else:
                check(total > B)
            print("cost", m, d, *(million(x) for x in prices), million(total))


if __name__ == "__main__":
    multiplicities()
    physical_example()
    inversions()
    report()
