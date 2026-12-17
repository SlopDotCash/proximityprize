#!/usr/bin/env python3
"""Local quadratic congruences and the distinct-pair inequality."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def check(ok):
    if not ok:
        raise ArithmeticError("quadratic lift test failed")


def order(a, p):
    return next((i for i, x in enumerate(a) if x % p), len(a))


def differences(a, b):
    return [x-y for x, y in zip(a, b)]


def sums(a, b):
    return [x+y for x, y in zip(a, b)]


def crt_test():
    # Jets at zero over F_3. Check the maximal compatible power
    # against direct search for the Taylor coefficients of A.
    p, depth = 3, 3
    jets = list(product(range(p), repeat=depth))
    rng = Random(1716)
    total = 0
    orders = set()
    for _ in range(1500):
        rows = rng.sample(jets, 4)
        hits = {i for i, a in enumerate(rows) if a[0] == rows[0][0] and rng.randrange(2)}
        data = [(order(differences(rows[i], rows[j]), p)-int({i, j} <= hits),
                 sums(rows[i], rows[j])) for i, j in combinations(range(4), 2)]
        direct = max(min(r+order(differences(y, a), p) for r, y in data) for a in jets)
        rho = min(max(r, s)+order(differences(y, z), p)
                  for (r, y), (s, z) in combinations(data, 2))
        check(min(depth, rho) == min(depth, direct))
        orders.add(min(depth, rho))
        total += 1
    check(orders == set(range(4)))
    print("CRT versus direct jet search", total, "orders", sorted(orders))


def cost_test():
    # Exhaust the class counts after fixing the order at the centre.
    m = 19
    tested = 0
    for w in range(13):
        for a in range(m+1):
            x = Q(a, m)
            y = (m-1)*Q(w, 2)+m*(x/2-Q(1, 16)*(1+Q(w, 2)))-x
            if not w:
                check(Q(a*(a-1), m) >= y)
                tested += 1
                continue
            if w % 2:
                check((m-1)*((w+1)//2) >= y)
                tested += 1
            for c in range(1+w//2):
                for l in range(m+1):
                    for h in range(max(0, a-(m-l)), min(l, a)+1):
                        if c == 0 and h not in [0, a]:
                            continue
                        same = l*(l-1)+(m-l)*(m-l-1)
                        marked = h*(h-1)+(a-h)*(a-h-1)
                        check((m-1)*c+Q(same*(w-2*c)+marked, m) >= y)
                        tested += 1
    check(19*3 > 56 >= 18*3)
    print("Local class counts", tested, "at population", m)


def main():
    crt_test()
    cost_test()
    # A numerical consequence at t/k=17/16, lambda=1/8, D<k.
    m = 2**126
    c = ((m-1)-m*Q(9, 64)+Q(17, 16))/(Q(m-1, 2)-Q(m, 128))
    check(c < Q(17461, 10000))
    print("Eighth-rate target: degree ratio below 1.7461")


if __name__ == "__main__":
    main()
