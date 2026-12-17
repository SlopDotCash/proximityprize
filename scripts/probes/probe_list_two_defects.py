"""Prices and an exhaustive small-field replay for two exceptional labels."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

from probe_list_uniform_anchor import BUDGET as B, bound, exact_cap, RADII


def check(ok):
    if not ok:
        raise AssertionError("two-defect check failed")


def prices():
    caps = {r: exact_cap(r) for r in RADII}
    u32 = bound(32, caps)
    u33 = bound(33, caps)
    u29 = F(comb(255, 3), comb(226, 3))*u32
    for m, limit in [(256, 5), (254, 9)]:
        for d in range(limit+1):
            n = m-d
            one = d*256*u32
            two = comb(d, 2)*(6*comb(n, 29)+256*comb(n, 2)**2*u29)/1350
            many = sum(F(comb(d, j)*comb(n, 32-j), 33-j) for j in range(3, d+1))
            dirty = (one+two+many)/B
            physical = dirty+F(986748 if n == 256 else 866356 if n == 255 else 761037, 10**6)
            direct = dirty+F(2**30*u33, B)
            if m == 256:
                check(physical < F(986748, 10**6) or d == 0)
                if d >= 2:
                    check(physical < F(982751, 10**6))
            else:
                check(direct < F(962581, 10**6))
                check(dirty+F(2**22*u33, B) < F(943507, 10**6))
            if d:
                print(m, d, "dirty, direct, physical in millionths, rounded up",
                      *(-(-10**6*x//1) for x in (dirty, direct, physical)))
    check(2**30*u33*10**6 < 19149*B)


def small():
    # Degree below 6, seven selected labels in mu_16. Always use both marks.
    p = 97
    roots = sorted({pow(8, j, p) for j in range(16)})
    check(len(roots) == 16 and pow(8, 16, p) == 1)
    a, b = roots[0], roots[3]
    clean = sorted(set(roots)-{a, b})
    da, db, c = 17, 25, 7

    def inv(x):
        return pow(x, -1, p)

    def loc(s, x):
        return prod(x-y for y in s) % p

    def value(x):
        return (x**6-c*inv(x)+(da if x == a else db if x == b else 0)) % p

    def leading(s):
        return sum(value(x)*inv(loc(set(s)-{x}, x)) for x in s) % p

    valid = {frozenset(s) for s in combinations(clean, 5)
             if leading((*s, a, b)) == 0}
    hits = 0
    recovered = {}
    for core in combinations(clean, 3):
        pairs = list(combinations(sorted(set(clean)-set(core)), 2))
        u = c*inv(a*b*prod(core)) % p
        first = -da*inv((a-b)*loc(core, a)) % p
        second = -db*inv((b-a)*loc(core, b)) % p
        buckets = defaultdict(list)
        for q in pairs:
            t = prod(q) % p
            r = loc(q, a)*inv(loc(q, b)) % p
            rhs = (1-u*inv(t))*loc(q, a) % p
            ok = (first+r*second-rhs) % p == 0
            check(ok == (frozenset((*core, *q)) in valid))
            if not ok or t == a*b % p:
                continue
            hits += 1
            check((a-b*r) % p != 0)
            k = (a-b*r)*inv(a-b)*(first*inv(r)+second) % p
            check(((t-u)*(t-a*b)-t*k) % p == 0)
            buckets[r].append((q, t, rhs))
        check(all(len(s) <= 2 and len(s) == len({t for _, t, _ in s})
                  for s in buckets.values()))
        counts = Counter({r: len(s) for r, s in buckets.items()})
        size = sum(counts.values())
        unequal = size**2-sum(n*n for n in counts.values())
        check(3*size <= 6+unequal)
        for r, s in combinations(buckets, 2):
            for q, _, x in buckets[r]:
                for other, _, y in buckets[s]:
                    key = u, q, other
                    check((s*x-r*y)*inv(s-r) % p == first)
                    check(recovered.setdefault(key, loc(core, a)) == loc(core, a))
    check(hits and recovered)
    print("Small grid: valid selectors, nonexceptional splits, keys",
          len(valid), hits, len(recovered))


if __name__ == "__main__":
    prices()
    small()
