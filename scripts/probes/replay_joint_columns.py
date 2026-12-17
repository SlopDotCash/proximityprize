#!/usr/bin/env python3
"""Check the closed joint-degree count against direct enumeration and four profiles."""

from replay_graded_layers import PROFILES

# Joint cap, agreement target, number of jet monomials and degree sum.
CASES = {
    2: (152, 725954410, 801785833, 384758715847),
    4: (194, 479063281, 1808953903, 1047589140159),
    8: (231, 316711252, 4118706006, 3053607908795),
    16: (271, 210466114, 9566367039, 9228102637095),
}


def triangle(n):
    return n * (n + 1) // 2


def stairs(n, length):
    return triangle(n) - triangle(max(n - length, 0))


def columns(t, w, cap):
    total = 0
    for r in range(min(cap, t, w // 2) + 1):
        base = w + 1 - 2 * r
        height = t + 1 - r
        total += stairs(base, r + 1) - stairs(max(0, base - height), r + 1)
    return total


def direct(t, w, cap):
    return sum(
        i + 2 * j + 3 * a <= w and j + a <= cap
        for i in range(t + 1)
        for j in range(t + 1 - i)
        for a in range(t + 1 - i - j)
    )


def main():
    for t in range(16):
        for w in range(24):
            for cap in range(18):
                if columns(t, w, cap) != direct(t, w, cap):
                    raise ValueError((t, w, cap))
    if {p[0] for p in PROFILES} != set(CASES):
        raise ValueError("incomplete set of schedules")
    for den, _, m, v, _, _, _, changes, *_ in PROFILES:
        cap, agreement, expected, degrees = CASES[den]
        count = moment = dimension = 0
        weights = dict(changes)
        for t in range(v + 1):
            if t in weights:
                w = weights[t]
            size = columns(t, w, cap)
            height = m * agreement - ((1 << 30) // den - 1) * t
            if height <= 0:
                raise ValueError("location height exhausted")
            count += size
            moment += t * size
            dimension += size * height
        if (count, moment) != (expected, degrees):
            raise ValueError((den, count, moment))
        print(f"1/{den}: cap {cap}, jets {count}, degree sum {moment}, dimension {dimension}")


if __name__ == "__main__":
    main()
