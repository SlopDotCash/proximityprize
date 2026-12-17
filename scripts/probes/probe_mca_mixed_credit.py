"""Replay the terminal certificate with exact ranks and mixed degree credits.

Run at the repository root with Python 3.12+, optionally followed by the first
and last index to replay. The old decision tree supplies the full case list.
Only changed test choices are stored here. Every inequality is recomputed.
"""

import sys
from pathlib import Path
from itertools import groupby
from json import loads

import probe_mca_two_mark_bounds as t
from probe_mca_two_mark_bounds import D, n, total, endpoints

if not __debug__:
    raise SystemExit("Run with assertions enabled")

A = t.A = 727_860_000
S = 10**7


def exact(row, db, dt, mix, check_all=False):
    """Return the normalized signed margins at the two factor heights."""
    w, d, ell, t0, j, lam, groups, profile, override, nest, weights, eta = row
    m = profile[0]
    P = profile[1:]
    opts = t.options(w, j, groups, nest, weights) if j else ()
    assert 0 <= mix <= S and (mix == 0 or (j and lam == eta == 0))
    assert dt >= 0
    for C, K, M, debit, theta in endpoints(w, d, ell, t0 if P[-1] else 0, profile):
        beta = theta - dt
        assert 0 <= eta <= beta and beta * M <= K
        if j:
            b = (override or m + (737 * theta * lam + 500) // 1000) + db
            assert b > eta
            base = M * (b * A - eta * (A - D)) + (K - beta * M) * D * lam - debit
            for a in range(lam + 1):
                if not eta and not mix and not check_all:
                    q = b - beta * a
                    assert q > a + max(x for x, y in opts)
                    # Further content costs n per unit. Each inner rank
                    # increment is at most K, so the finite options suffice.
                    worst = min(n * total(C, q - a - x) + K * y for x, y in opts)
                    yield (base - n * total(P, q) + worst) // (M * b)
                else:
                    for g in range(d + w + 1):
                        y = min(cost + n * max(0, g - a - x) for x, cost in opts)
                        q = b - (beta - eta) * a - eta * g
                        assert q > g
                        gain = (
                            base
                            + (K - M * eta) * y
                            - n * (total(P, q) - total(C, q - g))
                        )
                        # Mixing with the global degree bound requires
                        # checking all g, even when eta is zero.
                        gain = S * gain + mix * K * (max(d, 4) * D - y)
                        yield gain // (S * M * (b - eta))
        else:
            assert not (eta or lam or groups or override or weights or nest)
            z = max(d, 4)
            b = m + (theta * (735 * z + 450) + 500) // 1000 + db
            base = M * (b * A - beta * (A - D)) + (K - beta * M) * z * D - debit
            for g in range(d + w + 1):
                q = b - beta * g
                assert q > g and b > beta
                yield (base - n * (total(P, q) - total(C, q - g))) // (M * (b - beta))


def main():
    low, high = map(int, sys.argv[1:]) if len(sys.argv) > 1 else (3, 13)
    assert 3 <= low <= high <= 13
    t.controls()
    raw = loads(Path(__file__).with_name("mca_mixed_credit_choices.json").read_text())
    assert len(raw) == 2179
    assert sum(len(r) > 7 for r in raw) == 37
    changes = {idx: rest for idx, *rest in raw}
    assert len(raw) == len(changes) and all(0 <= i < 63990 for i in changes)
    ref = (
        (49, 630),
        (46, 2083),
        (43, 4978),
        (79, 9695),
        (72, 20118),
        (65, 17084),
        (85, 9204),
        (71, 81),
        (55, 55),
        (48, 48),
        (14, 14),
    )
    expected = (
        (9316, 25, 1, 214),
        (21662, 48, 6, 707),
        (46324, 191, 24, 24),
        (84754, 472, 30, 11),
        (160946, 854, 96, 44),
        (140120, 475, 13, 54),
        (101034, 106, 1, 73),
        (4486, 8, 0, 6501),
        (2786, 0, 0, 102905),
        (2254, 0, 0, 363696),
        (580, 0, 0, 624797),
    )
    assert len(expected) == len(ref) == 11
    assert sum(x[0] for x in expected) == 574262
    seen = set()
    print("index triples records tests adjusted mixed margin min_price_gap", flush=True)
    for w, chunk in groupby(enumerate(t.records()), lambda z: z[1][0]):
        if not low <= w <= high:
            continue
        seen.add(w)
        triples = rows = steps = adjusted = mixed = 0
        price_gap = w * t.B
        minimum = None
        for key, items in groupby(chunk, lambda z: z[1][:3]):
            triples += 1
            for i, row in items:
                rows += 1
                if i in changes:
                    db, dt, mix, prof, override, eta, *new_layers = changes[i]
                    prof = tuple(prof) if prof is not None else row[7]
                    override = override if override is not None else row[8]
                    eta = eta if eta is not None else row[-1]
                    assert row[3] or not prof[-1]
                    nest, weights = row[9:11]
                    if new_layers:
                        choice, weights = new_layers
                        nest = choice if choice is not None else nest
                        assert nest in (0, 1) and len(row[6]) == 1
                        assert not nest or all(row[6])
                        if weights is not None:
                            weights = tuple(weights)
                    row = (*row[:7], prof, override, nest, weights, eta)
                    vals = list(exact(row, db, dt, mix))
                    if i == 9731:
                        # Hold the profile, layers, intercept and g-range fixed.
                        assert mix == 1241203 and min(vals) == 1132350
                        assert min(exact(row, db, dt, 0, check_all=True)) == -18019
                    adjusted += 1
                    mixed += int(bool(mix))
                else:
                    vals = list(t.tests(row))
                cost, _ = t.price(*key, row[7])
                assert 0 < 45 * cost < w * t.B
                price_gap = min(price_gap, w * t.B - 45 * cost)
                assert min(vals) > 0, (i, key, min(vals))
                minimum = min(vals) if minimum is None else min(minimum, min(vals))
                steps += len(vals)
            total.cache_clear()
        assert (triples, rows) == ref[w - 3]
        assert (steps, adjusted, mixed, minimum) == expected[w - 3], (
            w,
            steps,
            adjusted,
            mixed,
            minimum,
        )
        print(w, triples, rows, steps, adjusted, mixed, minimum, price_gap, flush=True)
    assert seen == set(range(low, high + 1))
    print("Passed", low, "through", high, "at", A)


# Each row of mca_mixed_credit_choices.json contains the zero-based original record number, intercept
# change, slope reduction, mix numerator, and optional new profile, base
# intercept and eta. Optional last fields select grouping and weights.
if __name__ == "__main__":
    main()
