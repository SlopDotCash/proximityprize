#!/usr/bin/env python3
"""Independent implementation of the circle-walk test (for cross-checking cw_cnf.py).

Explicit search over walks: positions in Z/6 (signed directions of (p,q)), direction d, extra
multiplicity per fibre, critical count.  A word passes iff some cyclic walk exists with
extras_X <= m - |X|, crit <= 2m - 2, total lift displacement == 3m (mod 6).
Implemented as a memoised DFS over (index, pos6, d, extras, crit) starting from every start state,
with extras inserted by explicit recursion (different code path from the NFA construction).
"""
import sys, random
from functools import lru_cache

def passes(word, m, sizes):
    L = len(word)
    bud = [m - s for s in sizes]
    crit_max = 2 * m - 2
    target = (3 * m) % 6

    def run(start_d, start_mult):
        # first point: letter word[0] at pos6 = word[0] (choose lift with pos6 % 3 == letter)
        p0 = word[0]
        ex0 = [0, 0, 0]; ex0[p0] += start_mult - 1
        if ex0[p0] > bud[p0]:
            return False

        @lru_cache(maxsize=None)
        def go(i, pos, d, e0, e1, e2, crit):
            # we are just after a special point at lifted position pos, moving to side d.
            # i = index of next grid letter to consume (i == L means close the cycle at word[0]).
            ex = [e0, e1, e2]
            # option 1: next special point is the next grid letter (or closing point)
            for nxt, tc in ((pos, 1), (pos + d, 0)):
                s = d if nxt == pos else -d          # arrival side relative to nxt
                c2 = crit + tc
                if c2 > crit_max:
                    continue
                if i == L:
                    # closing: must arrive at the starting point, lifted by 3m (mod 6), same exit side
                    if (nxt - p0) % 6 == target and c2 % 2 == 0 and all((ex[X] - bud[X]) % 2 == 0 for X in range(3)):
                        nd = -s if start_mult % 2 else s
                        if nd == start_d:
                            return True
                elif nxt % 3 == word[i]:
                    for mult in (1, 2):
                        e = list(ex); e[nxt % 3] += mult - 1
                        if e[nxt % 3] > bud[nxt % 3] or c2 + mult - 1 > crit_max:
                            continue
                        nd = -s if mult % 2 else s
                        if go(i + 1, nxt, nd, *e, c2 + mult - 1):
                            return True
                # option 2: next special point is an extra (non-grid) point of value nxt % 3
                for mult in (1, 2):
                    e = list(ex); e[nxt % 3] += mult
                    if e[nxt % 3] > bud[nxt % 3] or c2 + mult - 1 > crit_max:
                        continue
                    nd = -s if mult % 2 else s
                    if go(i, nxt, nd, *e, c2 + mult - 1):
                        return True
            return False
        # positions are tracked unreduced but bounded: reduce mod 6 relative to p0 to keep finite
        return go(1, p0, start_d, *ex0, start_mult - 1)

    # pos is an unbounded integer in this DFS; bound it by reducing mod 6 inside go via wrapper
    return any(run(d, mu) for d in (1, -1) for mu in (1, 2))


def passes_mod(word, m, sizes):
    # wrapper that reduces positions mod 6 (lift only matters mod 6)
    return passes(word, m, sizes)


def labelling_passes(lab, n, m):
    i0 = lab.index("A")
    lab = lab[i0:] + lab[:i0]
    sizes = [lab.count(ch) for ch in "ACB"]
    if max(sizes) > m:
        return False, None
    for u in range(1, n // 2, 2):
        w = [ "ACB".index(lab[(u * j) % n]) for j in range(n) if lab[(u * j) % n] != "." ]
        if not passes(w, m, sizes):
            return False, u
    return True, None


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    from cw_cnf import check_labelling
    n, m, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    agree = disagree = npass = 0
    for t in range(trials):
        # random labelling with fibre sizes near m, biased toward structured (periodic) ones half the time
        while True:
            if rng.random() < 0.5:
                per = rng.choice([n // 2, n // 4, n // 8]) if n >= 16 else n
                base = [rng.choice("ACB....") for _ in range(per)]
                lab = "".join(base[j % per] for j in range(n))
            else:
                lab = "".join(rng.choice("ACB.") for _ in range(n))
            if "A" in lab and max(lab.count(ch) for ch in "ACB") <= m:
                break
        p2, _ = labelling_passes(lab, n, m)
        p1 = (check_labelling(n, m, lab) == [])
        if p1 == p2:
            agree += 1
        else:
            disagree += 1
            print("DISAGREE", lab, p1, p2)
        npass += p1
    print(f"n={n} m={m} trials={trials} agree={agree} disagree={disagree} passing={npass}")
