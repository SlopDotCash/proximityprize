"""Exhaustive check of the two-full parity lemmas on the exact censuses (mu_32, |A3| >= 4;
mu_64, |A3| >= 6), over every rotation of every class.

Level 0 (in-tree three-centre parity lemma): if the third fibre A3 has >= 3 points of exponent
class 0 mod 2, then h = 1_A1 - 1_A2 is antipodal (h(a + n/2) = h(a)) on the odd class.
Level 1 (section 9.1 of the report): if moreover A3 has >= 5 points in the class 0 mod 4, then
  (a) h is antipodal on the class 2 mod 4, and
  (b) h is invariant under a -> a + n/4 on the odd class (quarter-rotation closure).
A violation of a lemma would be a census class satisfying the hypothesis but not the conclusion.
usage: python3 check_level1.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_level1.py")

from analyze_twofull_structure import load


def check(n):
    res = load(n)
    stats = {"rot": 0, "L0_hyp": 0, "L0_bad": 0, "L1_hyp": 0, "L1a_bad": 0, "L1b_bad": 0,
             "L1_tight": 0}
    for m, (A1, A2, A3) in res:
        for c in range(n):  # rotate by c
            B1 = {(x + c) % n for x in A1}
            B2 = {(x + c) % n for x in A2}
            B3 = {(x + c) % n for x in A3}
            h = [0] * n
            for x in B1:
                h[x] = 1
            for x in B2:
                h[x] = -1
            stats["rot"] += 1
            ev = [x for x in B3 if x % 2 == 0]
            if len(ev) < 3:
                continue
            stats["L0_hyp"] += 1
            if any(h[a] != h[(a + n // 2) % n] for a in range(1, n, 2)):
                stats["L0_bad"] += 1
                continue
            q0 = [x for x in B3 if x % 4 == 0]
            if len(q0) < 5:
                continue
            stats["L1_hyp"] += 1
            if any(h[a] != h[(a + n // 2) % n] for a in range(2, n, 4)):
                stats["L1a_bad"] += 1
            if any(h[a] != h[(a + n // 4) % n] for a in range(1, n, 2)):
                stats["L1b_bad"] += 1
    print(f"n = {n}: {len(res)} classes, {stats}")


def tightness_example():
    """Level 1 needs 5 points: exhibit census classes with exactly 4 test points in the class
    0 mod 4 (and >= 3 even points) where the level-1 conclusion fails."""
    for n in (32, 64):
        cnt = 0
        for m, (A1, A2, A3) in load(n):
            for c in range(n):
                B1 = {(x + c) % n for x in A1}; B2 = {(x + c) % n for x in A2}; B3 = {(x + c) % n for x in A3}
                h = [0] * n
                for x in B1: h[x] = 1
                for x in B2: h[x] = -1
                if sum(1 for x in B3 if x % 2 == 0) >= 3 and sum(1 for x in B3 if x % 4 == 0) == 4:
                    if any(h[a] != h[(a + n // 4) % n] for a in range(1, n, 2)) or \
                       any(h[a] != h[(a + n // 2) % n] for a in range(2, n, 4)):
                        cnt += 1
                        if cnt == 1:
                            print(f"  n={n} m={m}: 4 test points in 0 mod 4, level-1 conclusion fails: "
                                  f"A1={sorted(B1)} A2={sorted(B2)} A3={sorted(B3)}")
        print(f"  n={n}: {cnt} rotated classes with exactly 4 points in 0 mod 4 violate the level-1 conclusion")


if __name__ == "__main__":
    check(32)
    check(64)
    tightness_example()
