#!/usr/bin/env python3
"""BLS quadratic outer maps in mca-conditioning.md.

The 2-primary character gives a necessary test. Buckets can have spurious
collisions. For the upper bounds even these collisions are harmless.
Requires NumPy. All array operations are on integers.
"""

from functools import cache

import numpy as np

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ODD = (P-1) >> 32
BASE = pow(7, ODD, P)
ZETA = pow(BASE, 2**22, P)
N = 512


@cache
def character(value: int) -> int:
    """Logarithm to BASE after projection onto the order 2^32 group."""
    assert value % P
    elt = pow(value, ODD, P)
    result = 0
    for i in range(32):
        bit = pow(elt, 1 << (31-i), P)
        if bit != 1:
            assert bit == P-1
            result += 1 << i
            elt = elt * pow(BASE, -(1 << i), P) % P
    assert elt == 1 and pow(BASE, result, P) == pow(value, ODD, P)
    return result


def grid(o: int) -> tuple[list[int], np.ndarray]:
    # o = -1 for the cyclic grid. Otherwise x_i = zeta^i + zeta^(o-i).
    order = 2*N
    exps = list(range(0, order, 2)) if o < 0 else list(range(o, N+1))
    powers = [pow(ZETA, j, P) for j in range(order)]
    points = [powers[i] if o < 0 else (powers[i]+powers[(o-i) % order]) % P
              for i in exps]
    assert len(set(points)) == len(exps)
    assert o < 0 or {(-x) % P for x in points} == set(points)
    chords = [0] + [character((1-x) % P) for x in powers[1:]]
    logs = np.zeros((len(points), len(points)), dtype=np.uint32)
    for i, a in enumerate(exps):
        for j, b in enumerate(exps):
            if i == j:
                continue
            val = a * character(ZETA) + chords[(b-a) % order]
            if o >= 0:
                assert (o-a-b) % order
                val += chords[(o-a-b) % order]
                assert ((points[i]-points[j]) -
                        powers[a]*(1-powers[(b-a) % order]) *
                        (1-powers[(o-a-b) % order])) % P == 0
            logs[i, j] = val % 2**32
    assert np.all((logs + np.uint32(1 << 31) == logs.T) | np.eye(len(points), dtype=bool))
    return points, logs


def check(o: int) -> None:
    points, logs = grid(o)
    pairs = [(a, b) for a in range(len(points)) for b in range(a+1, len(points))
             if (points[a]+points[b]) % P]
    # At most one discarded transposition unless the involution is negation.
    # For cyclic, conjugate an anchor to (0,b) in exponent indices.
    buckets = 1 if o < 0 else 11
    limit = 3 if o < 0 else 2
    count = 0
    for residue in range(buckets):
        indices = np.array(pairs[residue::buckets], dtype=np.int32)
        u, v = indices.T
        for pos, (a, b) in enumerate(indices):
            if o < 0 and a != 0:
                break
            start = 0 if o < 0 else pos+1
            x, y = u[start:], v[start:]
            keep = (x != a) & (x != b) & (y != a) & (y != b)
            if o < 0:
                # Such a second pair forces the reciprocal map with product ab.
                keep &= (x+y-a-b) % N != 0
            row = logs[:, a] - logs[:, b]
            keys = (row[x]+row[y])[keep]
            keys.sort()
            assert not np.any(keys[:-limit] == keys[limit:]), (o, a, b)
            count += keys.size
    print(f"o={o}, sites={len(points)}, pairs={len(pairs)}, "
          f"products={count}, transpositions <= {1+(limit+1)*buckets}", flush=True)


if __name__ == "__main__":
    assert ODD % 2 and pow(BASE, 2**31, P) == P-1
    assert pow(ZETA, 512, P) == P-1
    for parity in (-1, 0, 1):
        check(parity)
