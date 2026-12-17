#!/usr/bin/env python3
"""Off-core interpolation strengthens the joint contact moment. Exact standalone replay.
The 79 pre-existing rational dual rows are reused as data, with their local and
height-payment inequalities rechecked here. New files only; no assertions.
"""

from fractions import Fraction as F
from itertools import product

N = 2**30
D = 2**27 - 1
A0 = 321974000
A = 321921000
HEIGHT = 1023
COUNT = 0


def need(ok, message):
    global COUNT
    COUNT += 1
    if not ok:
        raise ArithmeticError(message)


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for x in range(lo, n + 1):
        for tail in partitions(n - x, x):
            yield (x,) + tail


DUALS = {
    (): ("1/3", "1/3"),
    (1,): ("0", "1/2", "1/2"),
    (1, 1): ("0", "1/2", "1/2"),
    (2,): ("0", "1/2", "1/2"),
    (1, 1, 1): ("1/14", "4/7", "4/7"),
    (1, 2): ("0", "0", "1/3", "2/3", "2/3"),
    (3,): ("0", "1", "1"),
    (1, 1, 1, 1): ("1/18", "2/3", "2/3"),
    (1, 1, 2): ("0", "0", "1/3", "2/3", "2/3"),
    (1, 3): ("0", "0", "0", "1", "1"),
    (2, 2): ("1/4", "1/2", "1/2"),
    (4,): ("0", "1", "1"),
    (1, 1, 1, 1, 1): ("1/20", "4/5", "4/5"),
    (1, 1, 1, 2): ("1/30", "0", "4/15", "4/5", "4/5"),
    (1, 1, 3): ("0", "0", "1/2", "1", "1"),
    (1, 2, 2): ("0", "3/10", "1/5", "4/5", "4/5"),
    (1, 4): ("0", "3/4", "1/4", "1/2", "1/2"),
    (2, 3): ("0", "0", "1", "1", "1"),
    (5,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1): ("1/20", "1", "1"),
    (1, 1, 1, 1, 2): ("1/24", "0", "1/4", "1", "1"),
    (1, 1, 1, 3): ("0", "0", "1/2", "1", "1"),
    (1, 1, 2, 2): ("0", "1/2", "0", "1", "1"),
    (1, 1, 4): ("0", "3/4", "1/4", "1/2", "1/2"),
    (1, 2, 3): ("0", "0", "0", "0", "0", "1", "1", "1"),
    (1, 5): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 2): ("1/6", "2/3", "2/3"),
    (2, 4): ("0", "0", "1", "1", "1"),
    (3, 3): ("1/2", "1", "1"),
    (6,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1, 1): ("1/20", "6/5", "6/5"),
    (1, 1, 1, 1, 1, 2): ("1/20", "0", "7/30", "19/15", "19/15"),
    (1, 1, 1, 1, 3): ("0", "0", "1/2", "4/3", "4/3"),
    (1, 1, 1, 2, 2): ("1/6", "1/2", "0", "4/3", "4/3"),
    (1, 1, 1, 4): ("0", "1/2", "1/2", "1", "1"),
    (1, 1, 2, 3): ("1/10", "0", "0", "0", "2/5", "1", "6/5", "6/5"),
    (1, 1, 5): ("0", "1", "0", "1/2", "1/2"),
    (1, 2, 2, 2): ("0", "5/18", "2/9", "4/3", "4/3"),
    (1, 2, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 3, 3): ("0", "1/2", "0", "1", "1"),
    (1, 6): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 3): ("0", "0", "1", "4/3", "4/3"),
    (2, 5): ("0", "1", "0", "1/2", "1/2"),
    (3, 4): ("0", "0", "1", "1", "1"),
    (7,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1, 1, 1): ("1/20", "7/5", "7/5"),
    (1, 1, 1, 1, 1, 1, 2): ("1/20", "0", "7/30", "22/15", "22/15"),
    (1, 1, 1, 1, 1, 3): ("1/20", "0", "9/20", "17/10", "17/10"),
    (1, 1, 1, 1, 2, 2): ("1/24", "1/4", "1/4", "3/2", "3/2"),
    (1, 1, 1, 1, 4): ("0", "1", "0", "1", "1"),
    (1, 1, 1, 2, 3): ("1/6", "0", "0", "0", "1/3", "1", "2", "2"),
    (1, 1, 1, 5): ("0", "1", "0", "1", "1"),
    (1, 1, 2, 2, 2): ("0", "1/4", "1/4", "3/2", "3/2"),
    (1, 1, 2, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 1, 3, 3): ("1/2", "1/2", "0", "2", "2"),
    (1, 1, 6): ("0", "1", "0", "1/2", "1/2"),
    (1, 2, 2, 3): ("0", "1/2", "0", "0", "0", "1", "2", "2"),
    (1, 2, 5): ("0", "0", "1", "0", "0", "0", "1", "1"),
    (1, 3, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 7): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 2, 2): ("1/6", "1", "1"),
    (2, 2, 4): ("0", "0", "1", "1", "1"),
    (2, 3, 3): ("0", "1/2", "1", "2", "2"),
    (2, 6): ("0", "1", "0", "1/2", "1/2"),
    (3, 5): ("0", "1", "0", "1", "1"),
    (4, 4): ("1/2", "1", "1"),
    (8,): ("1", "1/3", "1/3"),
}

ADJACENT_DUALS = {
    (): ("1/2", "1/2"),
    (1,): ("0", "1/2", "1/2"),
    (1, 1): ("1/6", "2/3", "2/3"),
    (2,): ("0", "1", "1"),
    (1, 1, 1): ("0", "1", "1"),
    (1, 2): ("0", "0", "0", "1", "1"),
    (3,): ("0", "1", "1"),
    (1, 1, 1, 1): ("1/12", "1", "1"),
    (1, 1, 2): ("0", "0", "1/2", "1", "1"),
    (1, 3): ("0", "0", "1", "2", "2"),
    (2, 2): ("1/2", "1", "1"),
    (4,): ("1", "1/2", "1/2"),
}

# name, degree, contact, alpha, off-contact price, excess slope,
# coefficient degree, cap at anchor, ordinary coefficient cap
ROWS = (
    ("E3", 11, 5, 0, 859000, F(1, 1000), 8, 8 * D, 9 * D),
    ("E2d", 10, 5, 0, 859000, F(1, 500), 8, 8 * D, 9 * D),
    ("E6", 6, 4, 0, 890000, F(1, 600), 4, 3 * A0 - 2 * D, 3 * A0 - D),
    ("E6", 7, 4, 0, 890000, F(1, 600), 4, 3 * A0 - 2 * D, 3 * A0 - D),
    ("Q2", 10, 5, 9000, 531000, F(1, 1000), 8, 8 * D, None),
)


def improved_rows(drop=53000, verbose=True):
    agreements = A0 - drop
    results = []
    cases = 0
    for name, dd, g0, alpha, off, beta, bd, bcap, ccap in ROWS:
        table = ADJACENT_DUALS if bd == 4 else DUALS
        need(
            set(table) == {p for a in range(bd + 1) for p in partitions(a)},
            "complete partition cover",
        )
        worst = (F(0), ())
        mixtures = {}
        for part, raw in table.items():
            es = sorted(set(part))
            ds = [part.count(e) for e in es]
            z = len(es)
            pairs = [(j, k) for j in range(z) for k in range(j + 1, z)]
            co = list(map(F, raw))
            diag = co[:z]
            cross = co[z:-2]
            vert, lam = co[-2:]
            need(len(co) == z + len(pairs) + 2 and min(co) >= 0, "dual signs")
            need(vert <= lam, "vertical payment")
            # Verify every high-contact local state; the first all-vertical
            # state and nonnegative weights cover the infinite vertical tail.
            for v in range((g0 + 1) // 2 + 1):
                for ms in product(*[range(d + 1) for d in ds]):
                    if 2 * v + sum(e * m for e, m in zip(es, ms)) < g0:
                        continue
                    price = vert * v + sum(
                        c * (m if d == 1 else m * (m - 1))
                        for c, m, d in zip(diag, ms, ds)
                    )
                    price += sum(c * ms[j] * ms[k] for (j, k), c in zip(pairs, cross))
                    need(price >= 1, ("local cover", part, v, ms))
            base = sum(
                c * (N - agreements + D if d == 1 else 2 * d * (d - 1) * D)
                for c, d in zip(diag, ds)
            )
            for j, d in enumerate(ds):
                old = diag[j] * (1 if d == 1 else 4 * (d - 1))
                old += sum(
                    c * 2 * (ds[k] if j == left else ds[left])
                    for (left, k), c in zip(pairs, cross)
                    if j in (left, k)
                )
                need(old <= es[j] * lam, ("old payment", part, j))
                mix = F(0)
                if d == 1 and diag[j]:
                    mix = min(F(1), (es[j] * lam - old) / diag[j])
                    need(0 <= mix <= 1, "convex mixing")
                    base -= diag[j] * mix * (agreements - 2 * D) * F(HEIGHT, HEIGHT + 1)
                need(
                    old + mix * diag[j] <= es[j] * lam, ("new excess payment", part, j)
                )
                if mix:
                    mixtures[(part, j)] = mix
            base += sum(c * 2 * ds[j] * ds[k] * D for (j, k), c in zip(pairs, cross))
            base += lam * (bcap - sum(part) * D)
            bound = base + max(0, drop - alpha) * max(F(N, off), lam / beta)
            worst = max(worst, (bound, part))
            cases += 1
        need(worst[0] < N, ("joint population contradiction", name, dd, worst))
        slack = N - worst[0]
        if ccap is not None:
            rootslack = (
                (g0 - 1) * agreements
                - ccap
                - max(0, drop - alpha) * max(F(N, off), 1 / beta)
            )
            need(rootslack > 0, ("ordinary coefficient", name, rootslack))
        else:
            rootslack = None
        results.append((name, dd, slack, rootslack, worst[1]))
        if verbose:
            print(
                "contact",
                name,
                dd,
                "strict slack",
                slack,
                "ordinary",
                rootslack,
                "worst",
                worst[1],
            )
    need(cases == 225, "global case census")
    return results


def controls():
    # Exact source count and contact-dimension implication at small inputs,
    # plus both integer branches t<=D and t>D. No matrix-rank assumption.
    for d in range(1, 9):
        for t in range(-2, 3 * d + 2):
            for height in (1, 3, 7, 1023):
                lower = F((2 * height + 1) * t - height * d, height + 1)
                if t <= d:
                    need(lower <= t, "trivial branch")
                else:
                    raw = sum((height - j + 1) * (t - d * j) for j in (0, 1))
                    need(
                        raw == (2 * height + 1) * t - height * d,
                        "source lattice identity",
                    )
                    for m in {max(0, t - 1), t, max(t, 2 * t - d - 1), 2 * t}:
                        need(
                            (raw > m * (height + 1)) == (F(m) < lower),
                            "strict interpolation test",
                        )
    # Cheap generic/algebraic populations pay the entire split, not just the
    # family used to construct the off-core interpolant.
    c = (4 * D + 2) * 9 - 2 * D
    on = 558 * c + 9 * (N - A + 1)
    off = HEIGHT * (2 * D + 2) + (N - A + 1)
    need(c * (A - D) >= N and (2 * D + 2) * (A - D) >= N, "generic branches paid")
    need(on + off < 3000000000000, "single branch population price")
    need(9 * D + 53000000 + 9 * D < 2**128, "characteristic guard")
    need(A > 2 * D, "positive moment improvement")
    print("population split on/off/total:", on, off, on + off)
    print("linear moment gain at zero excess:", F((A - 2 * D) * HEIGHT, HEIGHT + 1))


def main():
    controls()
    improved_rows()
    print("PASS", COUNT, "explicit checks; branch range through A=321921000")
    print("No unrestricted endpoint claimed by this coefficient certificate.")


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
