"""Exact count for the half-rate tapered profile. Requires only Python 3."""

from itertools import accumulate

A = 734149103
m, W, e, v, H = 147, 64, 30, 200, 9888
n, k = 2**30, 2**29
D = k - 1
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
Rc = (k * n + A - 1) // A


def shape(b):
    return W - 2 * b - (b >= 20) - (b >= 25) - (b >= 29)


def special(t, z):
    gate = (
        192
        if z == 0
        else 188
        if z == 1
        else 185
        if z == 2
        else 184
        if z == 3
        else 183
        if z < 12
        else 184
        if z < 19
        else 185
    )
    s = t + 3 * z
    if s < 209 and t + 2 * z >= gate:
        return (213 if s <= 187 else 211 if s <= 190 else 209) - s
    return None


def count(r, h):
    s = min(2 * r + 1, max(h, 0))
    return (s - s // 2) * (s // 2 + 1) - max(s - r, 0) * max(s - r - 1, 0) // 2


def cut_cost(t, lo, hi, u, b):
    r = 0 if b > t else count(t - b, hi - b) - count(t - b, lo - b)
    return r + sum(u[:b])


def check():
    # Count rows by output index and columns by second exponent, then
    # independently count through every available rectangular threshold.
    source = total = loss = 0
    ranks = []
    gain = changed = 0
    for t in range(v + 1):
        out = [0] * (2 * t + 2)
        for j in range(t + 1):
            for a in range(t - j + 1):
                out[a + 2 * j] += 1

        pref = [0] + list(accumulate(out))

        cols = [(a, b) for b in range(e + 1) for a in range(min(shape(b), t - b) + 1)]
        d = sum(m * A - D * t + a + 2 * b for a, b in cols)
        source += d * (H + 1 - t)
        total += len(cols) * (H + 1 - t)
        rank = 0
        for z in range(m + W):
            lo = max(0, W - z - t)
            hi = max(0, W + m - z - t)
            rows = pref[min(hi, len(out))] - pref[min(lo, len(out))]
            assert rows == count(t, hi) - count(t, lo)
            u = [0] * (e + 1)
            for a, b in cols:
                if a + 2 * b >= W - z:
                    u[b] += 1
            plain = min(rows, sum(u))
            q = special(t, z)

            selected = plain if q is None else cut_cost(t, lo, hi, u, q)
            assert selected == min(
                [plain] + [cut_cost(t, lo, hi, u, b) for b in range(1, e + 1)]
            ), (
                t,
                z,
                q,
                plain,
                selected,
            )
            rank += selected
            changed += int(q is not None)
            gain += plain - selected
        ranks.append(rank)
        loss += (m * A * len(cols) - d + n * rank) * (H + 1 - t)
    rows = sum(r * (H + 1 - t) for t, r in enumerate(ranks))
    chunks = [
        sum(ranks[t] * (H + 1 - t) for t in range(i, min(v + 1, i + 10)))
        for i in range(0, v + 1, 10)
    ]
    assert m * A * total - loss == source - n * rows > 0
    assert source - n * rows <= m * total
    assert D * v <= m * A and k * n <= Rc * A and ((n - k) // (2 * H) + 2) * A <= k * n
    assert min(shape(b) for b in range(e + 1)) >= 0
    g = W - 1
    b = 2 * (v - 1)
    w = (W + 1) // 2
    assert 2 * g < b
    deg = 6 * (H * g * g * (b - g) + 2 * H * g * (2 * w * b + v * g - 3 * w * g))
    cost = H + deg * Rc**3 + (e - 1) * deg * Rc**2
    for t in range(v + 1):
        u = max(1, 2 * (t - 1))
        cost += H * ((u + 2 * t) * Rc + (u**2 + 4 * t * u) * Rc**2)
    assert cost == 154083680138687105156104416817950719520 <= B
    assert (rows, source) == (75632200804, 81209457429371967574)
    assert (changed, gain) == (299, 4433)
    print(
        {
            "A": A,
            "safe": n - A,
            "gain": n - A - 339297731,
            "Rc": Rc,
            "H": H,
            "source": source,
            "rows": rows,
            "surplus": source - n * rows,
            "slope": m * total,
            "changed": changed,
            "rank_gain": gain,
            "cost": cost,
            "slack": B - cost,
            "chunks": chunks,
        }
    )
    return rows, chunks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
