"""Exact integer replica of the kernel replays in ThirdOrderOriginBlocks / ThirdOrderAllWidthLists.

Every function mirrors a Lean definition term for term (natural subtraction is tsub):

  countBelow            SecondOrderBlockCounts.countBelow
  countBelow3           ThirdOrderOriginBlocks.countBelow3   (sum over the weight-three exponent)
  blockBudget           ThirdOrderOriginBlocks.blockBudget
  sourceBudget          ThirdOrderOriginBlocks.sourceBudget
  fullBelow, fastBelow3 ThirdOrderAllWidthLists (closed form used only for kernel replay)
  fastBlock, fastSource ThirdOrderAllWidthLists (restricted block range, closed form)
  stageSum              ThirdOrderAllWidthLists.stageSum (common-order list charge numerator)

The script checks
  1. countBelow3 against brute-force enumeration of weight-(1,2,3) triples;
  2. the finite recurrence check that the kernel replays (t < 255, l < 170);
  3. fastBlock = blockBudget and fastSource = sourceBudget at the four production profiles;
  4. the certificate surplus 2^30 r < N, minimality at A - 1, and the jet cap;
  5. the common-order list bound directJetCommonOrderSum <= budget exactly (Fractions), for the
     budget 2^127 (`profiles`) and floor(P_BLS/2^128) (`bls_profiles`).
Run: timeout 600 nice -n 10 python3 scripts/probes/probe_third_order_lists.py
Search: ... probe_third_order_lists.py --search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)
"""
from fractions import Fraction as Fr

n = 2 ** 30


def tsub(a, b):
    return a - b if a > b else 0


def unrestricted(l):
    return (l - l // 2) * (l // 2 + 1)


def triangle(l):
    return l * tsub(l, 1) // 2


def countBelow(t, l):
    nn = min(l, 2 * t + 1)
    return tsub(unrestricted(nn), triangle(tsub(nn, t)))


def countBelow3(t, l):
    return sum(countBelow(t - c, tsub(l, 3 * c)) for c in range(t + 1))


def brute3(t, l):
    return sum(1 for a in range(t + 1) for b in range(t + 1 - a) for c in range(t + 1 - a - b)
               if a + 2 * b + 3 * c < l)


def fullBelow(l):
    return (2 * (l * l * l) + 15 * (l * l) + 30 * l + 25) // 72


def fastBelow3(t, l):
    if l <= t + 1:
        return fullBelow(l)
    if l <= 2 * t + 3:
        return tsub(fullBelow(l), fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2))
                    + fullBelow(tsub(l, t + 3)))
    if l <= 3 * t:
        return tsub(fullBelow(l) + fullBelow(tsub(l, 2 * t + 3)) + fullBelow(tsub(l, 2 * t + 4))
                    + fullBelow(tsub(l, 2 * t + 5)),
                    fullBelow(tsub(l, t + 1)) + fullBelow(tsub(l, t + 2)) + fullBelow(tsub(l, t + 3)))
    return (t + 1) * (t + 2) * (t + 3) // 6


def blockBudget(m, W, v):
    s = 0
    for t in range(v + 1):
        for z in range(W + m):
            s += min(tsub(countBelow3(t, tsub(W + m, z + t)), countBelow3(t, tsub(W, z + t))),
                     tsub(countBelow3(t, W + 1), countBelow3(t, tsub(W, z))))
    return s


def fastBlock(m, W, v):
    s = 0
    for t in range(v + 1):
        for z in range(tsub(W + m, t)):
            s += min(tsub(fastBelow3(t, tsub(W + m, z + t)), fastBelow3(t, tsub(W, z + t))),
                     tsub(fastBelow3(t, W + 1), fastBelow3(t, tsub(W, z))))
    return s


def sourceBudget(D, L, W, v):
    return sum(countBelow3(t, W + 1) * tsub(L, D * t) for t in range(v + 1))


def fastSource(D, L, W, v):
    return sum(fastBelow3(t, W + 1) * tsub(L, D * t) for t in range(v + 1))


def stageSum(K, v):
    return sum(j * (1 + 2 * K * tsub(j, 1)) ** 3 for j in range(v + 1))


def dsip(A, k):
    p = Fr(1)
    for t in range(3):
        p *= Fr((n - k + t + 1) * 1, A - k + t + 1)
    return p


# (k, A, m, W) in rate order; D = k - 1, v from the jet cap.
# `profiles` fit the budget 2^127 (every prime p >= 2^255); `bls_profiles` fit
# floor(P_BLS / 2^128) (every prime p >= P_BLS, the BLS12-381 scalar prime).
profiles = [
    (2 ** 29, 729949848, 93, 52),
    (2 ** 28, 483844342, 89, 70),
    (2 ** 27, 321176533, 85, 81),
    (2 ** 26, 214692631, 80, 89),
]
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B_BLS = P_BLS // 2 ** 128
bls_profiles = [
    (2 ** 29, 730024147, 91, 51),
    (2 ** 28, 483949490, 87, 68),
    (2 ** 27, 321276329, 83, 79),
    (2 ** 26, 214783064, 78, 86),
]


def least_A(k, m, W, budget, vmax):
    """Least A admitting a certificate for (m, W) whose common-order charge fits the budget."""
    D = k - 1
    num3 = (n - k + 1) * (n - k + 2) * (n - k + 3)
    best = None
    R = C0 = C1 = 0
    for v in range(vmax + 1):
        cW1 = fastBelow3(v, W + 1)
        R += sum(min(tsub(fastBelow3(v, tsub(W + m, z + v)), fastBelow3(v, tsub(W, z + v))),
                     tsub(cW1, fastBelow3(v, tsub(W, z)))) for z in range(tsub(W + m, v)))
        C0 += cW1
        C1 += v * cW1
        lowA, highA = -(-(D * v + 1) // m), (D * (v + 1)) // m
        A = max(lowA, (n * R + D * C1) // (m * C0) + 1)
        S = stageSum(k, v)

        def fits(a):
            return num3 * S <= budget * (a - k + 1) * (a - k + 2) * (a - k + 3)
        if A > highA or not fits(highA):
            continue
        lo, hi = A, highA
        if not fits(lo):
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (lo, mid) if fits(mid) else (mid, hi)
            A = hi
        if best is None or A < best:
            best = A
    return best


def check(table, budget, label):
    for (k, A, m, W) in table:
        D = k - 1
        v = (m * A - 1) // D
        assert m * A <= D * (v + 1) and v <= 255 and W + m < 170
        r = fastBlock(m, W, v)
        N = fastSource(D, m * A, W, v)
        assert r == blockBudget(m, W, v), "fast block sum differs"
        assert N == sourceBudget(D, m * A, W, v), "fast source sum differs"
        assert n * r < N
        v1 = (m * (A - 1) - 1) // D
        minimal = not (n * fastBlock(m, W, v1) < fastSource(D, m * (A - 1), W, v1))
        S = stageSum(k, v)
        bound = dsip(A, k) * S
        assert bound <= budget
        num = (n - k + 1) * (n - k + 2) * (n - k + 3)
        den = (A - k + 1) * (A - k + 2) * (A - k + 3)
        assert num * S <= budget * den
        blocks = sum(tsub(W + m, t) for t in range(v + 1))
        print(f"[{label}] rate 1/{n // k}: k={k} A={A} errors={n - A} m={m} W={W} v={v} r={r} "
              f"N={N} surplus={N - n * r} minimal_at_A={minimal} S={S} "
              f"bound={float(bound):.6e} <= {float(budget):.6e} blocks={blocks}")


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] != "--search":
        sys.exit("usage: probe_third_order_lists.py [--search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)]")
    if len(sys.argv) > 1:
        # e.g. --search 2 84 95 44 60 bls : rate, m range, W range, budget (bls or 127)
        if len(sys.argv) != 8:
            sys.exit("usage: probe_third_order_lists.py --search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)")
        if not all(a.isascii() and a.isdigit() for a in sys.argv[2:7]) or (sys.argv[7] != "bls" and not (sys.argv[7].isascii() and sys.argv[7].isdigit())):
            sys.exit("usage: probe_third_order_lists.py --search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)")
        try:
            rate, mlo, mhi, wlo, whi = map(int, sys.argv[2:7])
        except ValueError:
            sys.exit("usage: probe_third_order_lists.py --search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)")
        # A reversed range scanned nothing and exited 0, indistinguishable
        # from "no certificate in range"; a negative budget exponent made
        # the budget a fraction and likewise reported nothing.
        if rate not in (2, 4, 8, 16):
            sys.exit("rate must be one of 2, 4, 8, 16")
        if mlo < 1 or mlo > mhi:
            sys.exit("m range must satisfy 1 <= MLO <= MHI")
        if wlo < 0 or wlo > whi:
            sys.exit("W range must satisfy 0 <= WLO <= WHI")
        if sys.argv[7] == "bls":
            budget = B_BLS
        else:
            try:
                exponent = int(sys.argv[7])
            except ValueError:
                sys.exit("usage: probe_third_order_lists.py --search RATE MLO MHI WLO WHI (bls|LOG2BUDGET)")
            if exponent < 0:
                sys.exit("budget exponent must be non-negative")
            budget = 2 ** exponent
        k = n // rate
        found = []
        for m in range(mlo, mhi + 1):
            for W in range(wlo, whi + 1):
                vmax = min(255, int(m * {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}[rate] * rate) + 3)
                A = least_A(k, m, W, budget, vmax)
                if A is not None:
                    found.append((A, m, W))
        found.sort()
        for A, m, W in found[:5]:
            print(f"rate 1/{rate}: A={A} errors={n - A} m={m} W={W}")
        sys.exit()
    for t in range(12):
        for l in range(40):
            assert countBelow3(t, l) == brute3(t, l), (t, l)
    print("countBelow3 = brute force on t < 12, l < 40")
    assert all(fastBelow3(0, l) == countBelow(0, l) for l in range(170))
    assert all(fastBelow3(t + 1, l) == countBelow(t + 1, l) + fastBelow3(t, tsub(l, 3))
               for t in range(255) for l in range(170))
    print("finite recurrence check (t < 255, l < 170) passes")
    check(profiles, 2 ** 127, "2^127")
    print(f"B_BLS = floor(P_BLS/2^128) = {B_BLS}")
    check(bls_profiles, B_BLS, "BLS")
