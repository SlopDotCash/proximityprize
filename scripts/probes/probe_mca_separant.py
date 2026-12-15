"""Regular charts and proper auxiliary cuts for mca-separant.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import probe_mca_adaptive_contact as core
from probe_mca_higher_variation import B, cost, n
from probe_mca_hilbert_cuts import UNITS, direct5, mixed5


def graph(k, A, h, d, w):
    """Single-factor degree including the extra separant coordinate at index six or seven."""
    if w <= 4:
        return cost(k, A, h, d, w)
    assert 5 <= w <= 7
    c = w - 2
    b = max(d - 1, c + 1, 6)
    a = max(h - 1, b + 1, (n - A + k) // k)
    assert a > b > c >= 3 and (k + 1) * a >= n - A + 1
    dx = (720 * b - 330 * c) * c**3
    dy = 720 * (a - b) * c**3
    dz = 1080 * (2 * a * b - b * b) * c**2 - 1320 * a * c**3 + 425 * c**4
    m = 4 * (dx * h + dy * d + dz * w)
    if w >= 6:
        m += mixed5((a, b, c), (h, d, w), (h - 1, d - 1, w - 3))
    assert m > 0
    return (m * (k + 1) ** 4 + 4319) // 4320


def sixteenth(rate, D, A):
    assert rate == 16 and A == 214600000
    mid = (2200, 85, 24)
    end = (1300, 42, 12)
    std = {
        "primary": ((72, 82, 5780), []),
        "early": ((141, 164, 9000), []),
        "mid": ((3000, 3480, 250000), []),
        "peel": ((9000, 10260, 6000000), [(3, 3, 9, 4, 4 * D // 3), (3, 3, 9, 8), (3, 3, 8, 17)]),
        "short": (
            (6000, 7140, 192000),
            [
                (600, 18, 5, 18),
                (580, 12, 6, 12),
                (500, 24, 6, 24),
                (445, 31, 6, 31),
                (400, 36, 6, 36),
                (355, 39, 6, 39),
                (575, 3, 7, 4),
            ],
        ),
        "tall": ((9000, 10260, 6000000), [(3, 3, 7, 23)]),
    }
    rows = [
        (3, 1300, 42, 8, 4 * D, 9 * D, 3600, 3600, 4500000, 145, 4),
        (3, 1300, 42, 8, 9 * D, 12 * D, 3600, 3600, 4500000, 135, 5),
        (3, 1300, 42, 8, 12 * D, 15 * D, 3600, 3672, 4500000, 132, 5),
        (3, 1300, 42, 8, 15 * D, 17 * D, 3600, 3744, 4500000, 128, 5),
        (350, 1300, 42, 7, 21 * D, 23 * D, 24000, 27840, 400000000, 920, 6),
        *[
            (x, y, 42, 7, 4 * D, 21 * D, 6000, 7680, 20700, i, 6)
            for x, y, i in [
                (445, 465, 29),
                (455, 480, 28),
                (475, 500, 27),
                (500, 540, 25),
                (540, 575, 23),
            ]
        ],
    ]
    return mid, end, std, rows


def isolated(k, A, body, row, low):
    # Core verifies both local ranks and global dimensions for every degree.
    core.adaptive(k, A, body, row, single_low=low)
    _, h, d, w, left, right, m, W, H, i, b = row
    D = k - 1
    assert right <= d * D and (not low or i % 3 == 0)
    loss = 4 * i * (left - D) // 3 if low else i * (A - D + left)
    V = max(m + i * b + W + d, ((m + i * b) * A - loss - 1) // D)
    L = h, d, w + 2
    assert h > d > w + 2 and k * h >= n - A + 1
    assert all(mixed5(L, unit, (H, V, W)) > 0 for unit in UNITS)
    return (mixed5(L, (h, d, w), (H, V, W)) * 4 * k**3 + 4319) // 4320


def eighth(A):
    k = n // 8
    D = k - 1
    mid, term = (1170, 57, 18), (560, 32, 12)
    boxes = [(300, 14), (325, 13), (358, 12), (393, 11), (450, 10), (500, 9), (560, 8)]
    standard = {
        "primary": ((67, 64, 3200), []),
        "early": ((121, 118, 5000), []),
        "mid": ((1200, 1200, 45000), []),
        "peel": ((2200, 2112, 220000), [(3, 3, 8, 4)]),
        "short": ((6000, 6060, 112000), [(x + 1, y, 5, y) for x, y in boxes[:-1]]),
        "tall": ((12000, 11280, 20000000), [(3, 3, 7, 4), (2, 2, 6, 12), (2, 2, 5, 17)]),
    }
    bills = {}
    for name, (profile, corners) in standard.items():
        caps, surplus, strip = core.uniform(D, A, profile)
        print(name, profile, caps, surplus)
        if name == "primary":
            base = caps[0], caps[1], caps[2] + 2
            bills[name] = core.exceptional(k, A, base)
            continue
        bills[name] = core.price(k, A, caps, {"early": base, "mid": mid}.get(name, term))
        if name in ("early", "mid"):
            x, y, z = mid if name == "early" else term
            j = (z + 1) // 3
            corners = [(x + 1, 1, 3, 4), (y + 1, y + 1, 3, y + 1), (j, j, z - 1, max(4, j))]
        for corner in corners:
            print("strip", corner, strip(*corner, A - D))
    pivot = 3 * A + D
    assert 4 * D < pivot < 10 * D
    rows = [
        (2, 560, 10, 6, 4 * D, pivot, 120000, 101350, 200000000, 4920, 4),
        (2, 560, 10, 6, pivot, 10 * D, 120000, 101350, 200000000, 4920, 4),
        (2, 100, 12, 6, 10 * D, 12 * D, 120000, 106650, 200000000, 4910, 5),
        (100, 560, 12, 6, 10 * D, 12 * D, 120000, 106650, 200000000, 4900, 5),
        (2, 300, 17, 5, 15 * D, 17 * D, 120000, 127200, 200000000, 5570, 7),
    ]
    for j, row in enumerate(rows):
        bills["isolated" + str(j)] = isolated(k, A, term, row, j == 0)
    assert rows[0][4] == 4 * D and rows[2][5] == 12 * D
    assert rows[0][5] == rows[1][4] and rows[1][5] == rows[2][4]
    assert all(row[:2] == (2, 560) and row[3] == 6 for row in rows[:2])
    assert rows[2][:2] == (2, 100) and rows[3][:2] == (100, 560)
    assert rows[2][2:6] == rows[3][2:6] == (12, 6, 10 * D, 12 * D)
    assert rows[4][:6] == (2, 300, 17, 5, 15 * D, 17 * D)
    # Verify the disjoint alternatives, including two factors at w<=7.
    direct = []
    for w in (3, 4):
        direct.append(
            max(cost(k, A, h, d, w) for d in range((w + 2) // 3, 33) for h in range(d, 561))
        )
    for d in range(2, 33):
        for h in range(d, 561):
            assert (
                any(h <= x and d <= y for x, y in boxes)
                or any(h > x and d >= y for x, y in boxes[:-1])
                or (h <= 300 and d >= 15)
            )
    fives = [direct5(k, A, *box) for box in boxes]
    print("direct", direct, "index 5", fives)
    fixed = sum(bills.pop(name) for name in ["primary", "early", "mid", "peel"])
    prefix = {}
    for h in range(561):
        for d in range(33):
            prefix[h, d] = max(
                prefix.get((h - 1, d), 0),
                prefix.get((h, d - 1), 0),
                cost(k, A, h, d, 3) if 1 <= d <= h else 0,
            )
    pair = max(
        cost(k, A, h, d, 4) + prefix[560 - h, 32 - d] for d in range(2, 33) for h in range(d, 561)
    )
    print("pair 3+4", pair)
    last = max(2 * direct[0], direct[1], pair, *fives, *bills.values())
    print(bills, "fixed", fixed, "last", last, "slack", B - fixed - last)
    assert fixed + last <= B
    print("PASS", 8, n - A + 1)


if __name__ == "__main__":
    core.controls()
    eighth(322483511)
    core.check(16, 214600000, choose=sixteenth, direct_price=graph)
