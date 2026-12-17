"""Verify the depth-6 (M=256) and depth-8 (M=1024) uniform signature counts and 5-point DP windows."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def exact_flat_population(depth, target_v, target_s):
    table = {0: [1]}
    for _ in range(1, depth + 1):
        nxt = {}
        for rem in range(target_v + 1):
            half = []
            for a, mult in ((0, 1), (1, 2), (2, 1)):
                if rem - a in table:
                    term = [0] * a + [mult * c for c in table[rem - a]]
                    if len(term) > len(half):
                        half += [0] * (len(term) - len(half))
                    for idx, val in enumerate(term):
                        half[idx] += val
            if half:
                nxt[rem] = poly_mul(half, half)
        table = nxt
    full = []
    for a, mult in ((0, 1), (1, 2), (2, 1)):
        rem = target_v - a
        if rem in table:
            term = [0] * a + [mult * c for c in table[rem]]
            if len(term) > len(full):
                full += [0] * (len(term) - len(full))
            for idx, val in enumerate(term):
                full[idx] += val
    return full[target_s]


def win_base(d, v):
    return max(0, (v * ((1 << (d + 1)) - 1)) // (d + 1) - 2)


def occ(c):
    return 0 if c == 0 else (2 if c == 3 else 1)


def window_dp(max_depth):
    grid = [[sum(1 for c in range(4) if occ(c) == v == win_base(0, v) + i)
             for i in range(5)] for v in range(10)]
    out = [grid]
    for d in range(max_depth):
        nxt = []
        for v in range(10):
            b = win_base(d + 1, v)
            row = []
            for i in range(5):
                s = b + i
                acc = 0
                for c in range(4):
                    a = occ(c)
                    bp = win_base(d, v - a) if a <= v else 0
                    for j in range(5):
                        s1 = bp + j
                        if a <= v and a + s1 + bp <= s and (s - a - s1 - bp) < 5:
                            acc += grid[v - a][j] * grid[v - a][s - a - s1 - bp]
                row.append(acc)
            nxt.append(row)
        grid = nxt
        out.append(grid)
    return out


def main():
    exact6 = exact_flat_population(6, 7, 129)
    assert exact6 == 265450634053796770916538646158658818918213748
    grids = window_dp(8)
    win6 = grids[6][7][4]
    win8 = grids[8][9][4]
    assert win_base(6, 7) + 4 == 129
    assert win_base(8, 9) + 4 == 513
    assert win6 == 2855928204958610272006455846553625806503936
    assert 256 * (1 << 128) < win6 <= exact6
    assert 1024 * (1 << 512) < win8
    # Cross-check depth-4 exact population against QuotientMaskBudget.singles 0!
    assert exact_flat_population(4, 5, 33) == 12219257340
    print(f"d=6 exact={exact6}, window={win6} (> 256*2^128: True)")
    print(f"d=8 window={win8} (> 1024*2^512: True)")


if __name__ == "__main__":
    main()
