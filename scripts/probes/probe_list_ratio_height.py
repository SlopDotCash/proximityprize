#!/usr/bin/env python3
"""Uniform cubic ratio transfer. Integer height sieve and exact determinant norms."""

from functools import lru_cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from probe_list_uniform_anchor import BLS, SCALE, check, cosine


def sieve():
    # Upper bounds for 2^18 times the squared chord.
    table = [(2*SCALE-cosine(2*i)[0]+(1 << 46)-1) >> 46 for i in range(256)]
    table[128] = 4 << 18  # Exact squared diameter.
    check(max(table) <= 4 << 18)
    # If m/1024 <= x < (m+1)/1024, bound 1024*log2(x).
    for m in range(1024, 2048):
        v = (m+1)**1024
        k = (v-1).bit_length()-10240
        check(v <= 1 << (k+10240))
        table.append(k)
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"height")
        source = Path(__file__).with_suffix(".cpp")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", exe], check=True)
        output = run([exe], input=" ".join(map(str, table)), text=True,
                     check=True, capture_output=True).stdout
    buckets = {1 << j: [] for j in range(7)}
    for row in output.splitlines():
        d, i, j, k, h = map(int, row.split())
        check(0 < i < j < k < 256 and d not in (i, j, k))
        buckets[d].append((h, (i, j, k)))
    return buckets


def poly(factors):
    v = [1]+[0]*127
    for i in factors:
        w = v.copy()
        for j, a in enumerate(v):
            k = (i+j) % 256
            w[k % 128] += a if k >= 128 else -a
        v = w
    return v


def norm(v):
    # f(X) f(-X) in the squared variable, modulo X^len(v) + 1.
    while len(v) > 1:
        m = len(v)//2
        w = [0]*m
        for i, a in enumerate(v):
            if a:
                for j in range(i % 2, 2*m, 2):
                    k = (i+j)//2
                    w[k % m] += a*v[j]*(-1 if (k >= m) != (j % 2 == 1) else 1)
        v = w
    return abs(v[0])


@lru_cache(None)
def reflected_norm(d, indices):
    # Reflect the second triple. Multiplication by a root of unity
    # has no effect on the absolute norm.
    x = poly(indices)
    y = poly(tuple(i-d for i in indices))
    diff = x.copy()
    for j, val in enumerate(y):
        k = (j+3*d) % 256
        diff[k % 128] += val if k >= 128 else -val
    return norm(diff)


def determinant(d, a, b):
    indices = tuple(sorted(a + tuple((d-i) % 256 for i in b)))
    opposite = tuple(sorted((d-i) % 256 for i in indices))
    return reflected_norm(d, min(indices, opposite))


def main():
    check(BLS > 2**254 and BLS**2 > 2**508)
    check(norm(poly((1,))) == 2 and norm(poly((128,))) == 2**128)
    for d, bucket in sieve().items():
        count, maximum = 0, 0
        bucket.sort(reverse=True)
        for i, (h, a) in enumerate(bucket):
            if 2*h < 508*1024:
                break
            for z, b in bucket[i+1:]:
                if h+z < 508*1024:
                    break
                count += 1
                result = determinant(d, a, b)
                common = sum(min(sum(x & -x for x in t),
                                 sum((x-d) & -(x-d) for x in t)) for t in (a, b))
                check(result % (1 << common) == 0)
                maximum = max(maximum, (result >> common).bit_length())
                check(result >> common < 2**508)
        print("Spacing", d, "retained", len(bucket), "tested", count, "maximum bits", maximum)


if __name__ == "__main__":
    main()
