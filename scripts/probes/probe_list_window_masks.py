"""Exact counts and finite tests for common erasures in folded windows.

The list experiment enumerates every received word modulo code translation
at n=8,k=4. The reference masks never enter the interpolation routine.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def check(value):
    if not value:
        raise AssertionError("rotated window verification failed")


def cap(n, k, h, s, tau):
    check(k <= tau <= n and (h >= k or k % h == 0))
    check(s <= h and s*(tau-k+1) > n-tau)
    if h >= k:
        return 1 + (n-tau)//(tau-k+1)
    check(h <= n-tau)
    tail = F(1)
    last = F(0)
    for a in range(k-1, -1, -h):
        charge = (n-tau)*tail/(tau-a)
        check(charge >= last)
        check(charge*(n-a) == (n-tau)*(tail+charge))
        tail += charge
        last = charge
    check(tail == prod(F(n-a, tau-a) for a in range(h-1, k, h)))
    return int(1+(s-1)*(tail-1))


def production():
    n = 2**30
    budget = 154095187621958656428822154526901524485
    rows = [
        (2, 549453858, 24, 83, 75507, 93, 24442601100),
        (4, 278921216, 24, 152, 34584, 82, 34468794284580),
        (8, 142606336, 23, 223, 18893, 98, 567157193),
        (16, 71303168, 22, 482, 4387, 115, 4460),
    ]
    for d, t, base, s, b, bits, packed in rows:
        k = n//d
        tau = t - (s-1)*b
        costs = [2**(a-2)*cap(n, k, 2**a, s, tau) for a in range(base, 31)]
        u = sum(costs)
        check(2**(bits-1) <= u < 2**bits < budget)
        check(budget//u+1 == packed)
        print(f"rate 1/{d}, order >= 2^{base}, s={s}, b={b}, effective={tau}, "
              f"union={u}, packing={packed}")


def rotate(mask, step, n):
    step %= n
    return (mask >> step) | ((mask & ((1 << step)-1)) << (n-step))


def masks(n, step, s):
    """For each H, return a bitset indexed by all eligible references R."""
    count = 1 << n
    qualifications = [0]*count
    charges = 0
    for ref in range(count):
        pattern = [rotate(ref, i*step, n) for i in range(s)]
        active = 0
        for layer in pattern:
            active |= layer
        allowance = active.bit_count() - ref.bit_count()
        check(all((active & ~layer).bit_count() == allowance for layer in pattern))
        for hits in range(count):
            meet = count-1
            for i in range(s):
                omission = active & ~pattern[i]
                meet &= rotate(hits, i*step, n) | omission
            rise = rotate(hits, step, n)
            ref_rise = rotate(ref, step, n)
            # H-R ranges from -1 to 1. Compare both integer thresholds.
            loss = ((hits & ~ref) & ~(rise & ~ref_rise)).bit_count()
            loss += ((ref_rise & ~rise) & ~(ref & ~hits)).bit_count()
            score = hits.bit_count() - (s-1)*loss
            check(meet.bit_count() >= score + allowance)
            if score >= 5:
                qualifications[hits] |= 1 << ref
            charges += 1
    print("Window charges:", n, step, s, charges)
    return qualifications


def words():
    p, n, k = 17, 8, 4
    grid = [pow(2, i, p) for i in range(n)]
    check(len(set(grid)) == n)
    # Enumerate the 4-dimensional quotient of all words by the code. A
    # nonzero representative can be scaled to have first nonzero entry 1.
    centres = [(0,)*k]
    for j in range(k):
        centres.extend((0,)*j + (1,) + rest for rest in product(range(p), repeat=k-j-1))
    check(1+(len(centres)-1)*(p-1) == p**(n-k))
    supports = [set() for _ in centres]
    # A t-subset is a support precisely when interpolation at its first
    # k sites succeeds at its last site. Extend to the entire grid.
    for chosen in combinations(range(n), k+1):
        anchors = chosen[:-1]
        rows = []
        for x in grid:
            row = [0]*(n-k)
            for a in anchors:
                if a < k:
                    continue
                row[a-k] = prod((x-grid[b])*pow(grid[a]-grid[b], -1, p)
                                for b in anchors if b != a) % p
            rows.append(row)

        def hit(j, v):
            expected = 0 if j < k else v[j-k]
            return sum(a*b for a, b in zip(rows[j], v)) % p == expected

        for at, v in enumerate(centres):
            if hit(chosen[-1], v):
                supports[at].add(sum(1 << i for i in range(n) if hit(i, v)))
    # Include the existential choice of any marking, not just the full set.
    for step, s in [(4, 2), (2, 2), (1, 2), (2, 3), (1, 4)]:
        h = n//step
        possible = masks(n, step, s)
        for bit in range(n):
            for hits in range(1 << n):
                if hits & (1 << bit):
                    possible[hits] |= possible[hits ^ (1 << bit)]
        bound = cap(n, k, h, s, 5)
        histogram = Counter()
        for group in supports:
            levels = [(1 << (1 << n))-1]
            for hits in group:
                q = possible[hits]
                for i in reversed(range(1, len(levels)+1)):
                    term = levels[i-1] & q
                    if term and i == len(levels):
                        levels.append(term)
                    elif i < len(levels):
                        levels[i] |= term
            histogram[len(levels)-1] += 1
        check(max(histogram) <= bound)
        print(f"order={h}, s={s}, cap={bound}, actual={max(histogram)}, "
              f"normalised centres={sum(histogram.values())}")


if __name__ == "__main__":
    production()
    words()
