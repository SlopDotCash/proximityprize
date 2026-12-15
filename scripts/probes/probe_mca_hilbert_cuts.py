"""Integer verification for mca-hilbert-cuts.md. Run with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import pairwise

import probe_mca_adaptive_contact as core
from probe_mca_higher_variation import B, cost, dual, n

UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def mixed5(body, g, u):
    """4320 times the degree bound on a five-coordinate intersection."""
    a, b, c = body
    x, y, z = g
    r, s, t = u
    q = 360 * (2 * a * b - b * b) - 330 * a * c + 85 * c * c

    def grad(i, j, l):
        return (720 * b - 330 * c) * i + 720 * (a - b) * j + (170 * c - 330 * a) * l

    cross = 720 * (x * s + r * y - y * s) - 330 * (x * t + r * z) + 170 * z * t
    return c**3 * cross + 3 * c**2 * (t * grad(*g) + z * grad(*u)) + 6 * c * z * t * q


def reserved_price(k, A, caps, body):
    if caps[0] == 3500:
        assert body == (1936, 108, 48) and caps == (3500, 215, 92)
        # The survivor spends at least (146,10,4) of the primary caps.
        g = (1936 - 146, 108 - 10, 46 - 4)
    elif caps[0] == 54000:
        assert body == (640, 34, 12) and caps == (54000, 1630, 702)
        g = (640, 34, 10)
    else:
        return core.price(k, A, caps, body)
    a, b, w = g
    L = a, b, w + 2
    assert a > b > w + 2 >= 3 and k * a >= n - A + 1
    assert all(mixed5(L, e, caps) > 0 for e in UNITS)
    return (mixed5(L, g, caps) * 4 * k**3 + 4319) // 4320


def new_profiles(rate, D, A):
    middle, terminal, standard, extra = core.profiles(rate, D, A)
    if rate == 4:
        standard["mid"] = ((900, 702, 54000), [(2, 2, 6, 4)])
        split = 5 * A + D
        common = 3500000, 2914450, 152500000000
        extra[1:] = [
            (150, 175, 10, 4, 10 * D, split, *common, 174100, 6),
            (150, 175, 10, 4, split, 11 * D, *common, 165000, 6),
        ]
    else:
        assert rate == 16
        standard["primary"] = ((71, 82, 4545), [])
        standard["peel"] = ((9000, 10260, 4600000), standard["peel"][1])
        extra[4] = (366, 1300, 18, 7, 18 * D, 19 * D - 1, 1600000, 1831680, 100000000000, 63367, 6)
    return middle, terminal, standard, extra


def outside(rate, D, A):
    assert rate == 4
    middle, terminal, standard, extra = new_profiles(rate, D, A)
    return middle, terminal, standard, extra[:1]


def cut_price(k, A, body, row, low_order=False):
    # Replay all ranks and all integer breakpoints with the original verifier.
    original = core.adaptive(k, A, body, row, low_order)
    _, h, d, w, left, right, m, W, H, i, b = row
    if not low_order and d != 18:
        return original
    D = k - 1
    V = max(m + i * b + W + d, ((m + i * b) * A - i * (A - D + left) - 1) // D)
    if low_order:
        assert (w, h, d) == (4, 175, 10)
        j = W // 3
        a, b, c = 174, 9, 2
        # Directional derivative of normalized four-dimensional volume.
        dx = 3 * c * c * (2 * b - c)
        dy = 6 * c * c * (a - b)
        dz = 6 * c * (2 * a * b - b * b) - 9 * a * c * c + 7 * c**3 // 2
        return ((dx * (H + a * j) + dy * (V + b * j) + dz * (W + j) + 3) // 4) * (k + 4) ** 3
    assert (k, h, d, w) == (n // 16, 1300, 18, 7) and right < 19 * D
    L = (6236, 82, 24)
    r, t = 3, 13981014
    assert L[0] > L[1] > L[2] and L[2] % 12 == 0 and t * L[0] >= n - A + 1
    target = (1 + k * (h - 1), 1 + k * (d - 1), 4 + k * (w - 2))
    for cap, graph, terminal in zip(L, (h, d, w + 1), target, strict=True):
        assert r * graph <= cap and terminal <= t * cap
    assert all(dual(*L, *e, H, V, W) > 0 for e in UNITS)
    return (dual(*L, h, d, w, H, V, W) // (20736 * r)) * t**3


def direct5(k, A, h, d):
    """One Hilbert difference for the chart retaining U3, with U4 eliminated."""
    a, b, c = h - 1, d - 1, 3
    assert a > b > c and (k + 2) * a >= n - A + 1 and k % 2 == 0
    dx = (720 * b - 330 * c) * c**3
    dy = 720 * (a - b) * c**3
    dz = 1080 * (2 * a * b - b * b) * c**2 - 1320 * a * c**3 + 425 * c**4
    return ((dx * h + dy * d + dz * 5) * (k + 2) ** 4 + 1079) // 1080


def eighth(A):
    k = n // 8
    D = k - 1
    gamma = A - D
    middle, terminal = (1150, 48, 18), (535, 28, 12)
    _, _, profiles, _ = core.profiles(8, D, A)
    profiles["primary"] = ((61, 58, 3100), [])
    profiles["peel"] = (profiles["peel"][0], [(3, 3, 8, 4)])
    profiles["short"] = (profiles["short"][0], [(290, 6, 5, 6)])
    profiles["tall"] = (profiles["tall"][0], [(3, 3, 7, 4), (2, 2, 6, 9), (2, 2, 5, 15)])
    bills, margins = {}, []
    for name, (profile, corners) in profiles.items():
        caps, surplus, strip = core.uniform(D, A, profile)
        print("uniform", name, profile, "V", caps[1], "surplus", surplus)
        if name == "primary":
            base = caps[0], caps[1], caps[2] + 2
            bills[name] = core.exceptional(k, A, base)
            continue
        bills[name] = core.price(k, A, caps, {"early": base, "mid": middle}.get(name, terminal))
        if name in ("early", "mid"):
            x, y, z = middle if name == "early" else terminal
            j = (z + 1) // 3
            corners = [(x + 1, 1, 3, 4), (y + 1, y + 1, 3, y + 1), (j, j, z - 1, max(j, 4))]
        for x, y, z, r in corners:
            margins.append(strip(x, y, z, r, gamma))
        if name == "tall":
            Q = 4 * D + 3 * gamma
            cuts = [4 * D, 7 * D, 8 * D, Q - 3000000, Q - 1000000, Q - 100000, Q - 10000, Q, 9 * D]
            for left, right in pairwise(cuts):
                assert left < right
                eta = min(gamma, (right - 1 - 4 * D) // 3)
                margins.append(strip(139, 2, 6, None, eta, lower=left))
    print("strip checks", len(margins), "smallest margin", min(margins))
    assert len(margins) == 19
    fixed = sum(bills[name] for name in ("primary", "early", "mid", "peel"))
    print("label charges", bills)

    def largest(w, H, V):
        value = max(
            (cost(k, A, h, d, w), h, d, w)
            for d in range((w + 2) // 3, V + 1)
            for h in range(d, H + 1)
        )
        print("direct", value)
        return value[0]

    a, b = (largest(w, 535, 28) for w in (3, 4))
    five = direct5(k, A, 289, 14), direct5(k, A, 535, 5)
    print("index five", five)
    last = max(2 * a, a + b, *five, largest(6, 138, 8), bills["short"], bills["tall"])
    print("fixed", fixed, "final", last, "slack", B - fixed - last)
    assert 0 < last <= B - fixed
    print("PASS", 8, n - A + 1)


if __name__ == "__main__":
    core.controls()
    eighth(322930100)
    core.check(4, 486431063, choose=new_profiles, removal=reserved_price, local_cut=cut_price)
    core.check(4, 486431063, choose=outside, exclude_reserved=True)
    core.check(16, 214809511, choose=new_profiles, local_cut=cut_price)
