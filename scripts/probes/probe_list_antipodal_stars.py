#!/usr/bin/env python3
"""Construct and verify two families of antipodal cycles at one message over BLS."""

from collections import Counter
from itertools import combinations
from math import comb

from probe_list_uniform_anchor import BLS as p, check


def stars(groups, size):
    count = groups*size
    n = 2*(count-groups)
    z = pow(7, (p-1)//256, p)
    grid = [pow(z, i, p) for i in range(256)]
    check(grid[128] == p-1)
    small = grid[::8]
    base = small+[grid[1]]
    b = grid[2]
    data = [x for x in grid if x not in (b, -b % p)]
    whole = [x for x in grid[:128] if x not in base and x != b]
    check(len(whole) == 110)
    check(comb(32, 2)-16 > 160+13*16)
    check(2*108-1 < 216)
    candidates = [tuple(sorted((x, y))) for x, y in combinations(small, 2) if (x+y) % p]

    def opposite(q):
        return tuple(sorted(-x % p for x in q))

    def ratio(q, x):
        return (x-q[0])*(x-q[1])*pow(x, -1, p) % p

    def vanisher(s, x):
        v = 1
        for a in s:
            v = v*(x-a) % p
        return v

    def value(g, x):
        q, c, _, _ = g
        return c*pow(ratio(q, x), -1, p) % p

    claimed = {}
    used = set()
    messages = []
    for start in range(0, count, size):
        x = whole[start]
        local = {x: 1, -x % p: 1}
        new = []
        for y in whole[start+1:start+size]:
            for q in candidates:
                if q in used:
                    continue
                c = ratio(q, x)
                v = c * pow(ratio(q, y), -1, p) % p
                if v in local.values():
                    continue
                extra = [(q, c, x, y), (opposite(q), -c % p, -x % p, -y % p)]
                trial = {**local, y: v, -y % p: v}
                if any((value(g, a) == u) != (a in g[2:]) for a, u in trial.items()
                       for g in new+extra if g in extra or a in (y, -y % p)):
                    continue
                new += extra
                used.update(g[0] for g in extra)
                local = trial
                break
            else:
                raise ArithmeticError("no deletion available")
        scale = 1
        while (any(scale*u % p in claimed.values() for u in local.values())
               or any(scale*u % p == value(g, a) for a, u in local.items() for g in messages)
               or any(u == scale*value(g, a) % p for a, u in claimed.items() for g in new)):
            scale += 1
        claimed.update({a: scale*u % p for a, u in local.items()})
        messages.extend((q, c*scale % p, a, d) for q, c, a, d in new)

    for a in data:
        if a in base or a in claimed:
            continue
        v = 1
        blocked = set(claimed.values()) | {value(g, a) for g in messages}
        while v in blocked:
            v += 1
        claimed[a] = v
    check(Counter(Counter(claimed.values()).values()) == {2: count, 1: 221-2*count})
    check(claimed[whole[-1]] != claimed[-whole[-1] % p])
    check(len(used) == len(messages) == n)
    word = {a: vanisher(base, a)*claimed.get(a, 0)*pow(a, -1, p) % p for a in data}
    check({a for a in data if word[a] == 0} == set(base))
    predictions = {0}
    for q, c, x, y in messages:
        core = set(base)-set(q)
        check(len(core) == 31 and (x*y-q[0]*q[1]) % p)
        hits = {a for a in data if c*vanisher(core, a) % p == word[a]}
        check(hits == core | {x, y})
        predictions.add(c*vanisher(core, b) % p)
    for first, second in zip(messages[::2], messages[1::2]):
        q, c, a, d = first
        check(second == (opposite(q), -c % p, -a % p, -d % p))
        check(claimed[a] == claimed[-a % p] and claimed[d] == claimed[-d % p])
        check(claimed[a] != claimed[d])
    check(len(predictions) == n+1)
    print(n+1, "messages with exactly 33 agreements each,", len(predictions), "predictions")
    print(count, "antipodal levels,", 221-2*count, "singletons,",
          n//2, "exact parallel cycles at zero")


if __name__ == "__main__":
    stars(27, 4)
    stars(1, 109)
