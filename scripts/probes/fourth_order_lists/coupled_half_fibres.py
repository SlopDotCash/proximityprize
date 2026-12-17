"""Exact BLS exchange charges and half-fibre population bounds. Requires C++17 and GMP."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: coupled_half_fibres.py")


import os
import subprocess
from fractions import Fraction as F
from functools import cache
from math import comb as C
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P >> 128
G = 2**22
H = 2 * G
D = 128 * G - 1
A = 131 * G + 131

# Equal products go to the same bucket. Truncating a residue can only raise
# the maximum. Keep two low bits for charges and use separate buckets for them.
EXCHANGE = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <gmpxx.h>
#include <vector>
int main(int argc, char **argv) {
  assert(argc == 2);
  mpz_class p(argv[1]);
  mpz_class e = (p - 1) / 256, z = 7;
  mpz_powm(z.get_mpz_t(), z.get_mpz_t(), e.get_mpz_t(), p.get_mpz_t());
  mpz_class a[256], r[256], t, b;
  a[0] = 1;
  for (int i = 1; i < 256; i++)
    a[i] = a[i - 1] * z % p;
  assert(a[128] == p - 1);
  std::vector<uint64_t> v[4096];
  for (int d = 1; d <= 128; ++d) {
    for (auto &h : v)
      h.clear();
    for (int i = 1; i < 256; i++)
      if (i != d) {
        t = a[i] - a[d];
        int ok = mpz_invert(t.get_mpz_t(), t.get_mpz_t(), p.get_mpz_t());
        assert(ok);
        r[i] = (a[i] - 1) * t % p;
      }
    int count = 0;
    for (int i = 1; i < 256; i++)
      if (i != d)
        for (int j = i + 1; j < 256; j++)
          if (j != d) {
            b = r[i] * r[j] % p;
            for (int k = j + 1; k < 256; k++)
              if (k != d) {
                ++count;
                auto ps = [&](int m) {
                  return ((i + j) & 255) == m || ((j + k) & 255) == m ||
                         ((i + k) & 255) == m;
                };
                auto df = [&](int m) {
                  return j - i == m || k - j == m || k - i == m;
                };
                auto has = [&](int m) { return i == m || j == m || k == m; };
                int c = ps(d) ? (df(128) || (has(128) && has(128 + d)))
                              : 1 + (df(d) || df(256 - d) || ps(d + 128));
                // Antipodal displacement counts triples, without charge
                // weighting.
                if (d == 128)
                  c = 1;
                if (!c)
                  continue;
                mpz_mul(t.get_mpz_t(), b.get_mpz_t(), r[k].get_mpz_t());
                mpz_mod(t.get_mpz_t(), t.get_mpz_t(), p.get_mpz_t());
                uint64_t key = mpz_get_ui(t.get_mpz_t());
                v[key & 4095].push_back((key & ~uint64_t(3)) | c);
              }
          }
    assert(count == 254 * 253 * 252 / 6);
    int mx = 0;
    for (auto &h : v) {
      std::sort(h.begin(), h.end());
      uint64_t old = 0;
      int cost = 0;
      for (auto x : h) {
        if ((x >> 2) != old) {
          cost = 0;
          old = x >> 2;
        }
        cost += x & 3;
        mx = std::max(mx, cost);
      }
    }
    printf("%d %d %d\n", d, mx, count);
    fflush(stdout);
    assert(mx <= (d == 128 ? 252 : 8));
  }
}
"""


def exchanges():
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "exchange"
        flags = []
        for prefix in ("/opt/homebrew", "/usr/local"):
            if Path(prefix, "include/gmpxx.h").exists():
                flags = ["-isystem", f"{prefix}/include", f"-L{prefix}/lib"]
                break
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                *flags,
                "-x",
                "c++",
                "-",
                "-o",
                exe,
                "-lgmpxx",
                "-lgmp",
            ],
            input=EXCHANGE,
            text=True,
            check=True,
        )
        rows = subprocess.check_output([exe, str(P)], text=True).splitlines()
    assert len(rows) == 128
    for j, line in enumerate(rows, 1):
        d, c, n = map(int, line.split())
        assert d == j and n == C(254, 3) and c <= (252 if j == 128 else 8)
    print("BLS triples checked", len(rows) * C(254, 3))


def price(c):
    return F(256 * G - c, A - c)


def rotated(q, index):
    def cap(i, r):
        base = D - H * ((i - 1) // 2)
        shift = H * (130 - i - q) + H * index * (q - r + i) // (4 * (index - 1))
        return max(D - H * (i - 1), min(base, shift))

    return max(
        prod(price(cap(i, r)) for i in range(1, r + 1)) for r in range(2, 129 - q)
    )


def higher(q, rank):
    def cap(j):
        d, b = divmod(j, rank)
        c = D - H * d
        return c if not b else q * (c - H) // (q - 1)

    return prod(price(cap(j)) for j in range(64 * rank - q * (rank - 1)))


def columns(n, t, x):
    return C(x, t - 2) * (n - x) + C(x, t - 1)


@cache
def full(i, n, extra=0):
    t = i + 2
    w = columns(n, t, t)
    pairs = C(n - t, 2)
    bound = F(C(n, t - 1) * (w + 36 * pairs), w * w)
    for x in range(t, n + 1):
        assert columns(n, t, x) * C(t, 2) * pairs >= w * C(x, t - 2) * C(n - x, 2)
    return bound * max(
        F(w * (x - t - extra + 1), columns(n, t, x)) for x in range(t + extra, n + 1)
    )


@cache
def ordinary(i, d, n, extra):
    if d == 0:
        return full(i, n, extra)
    a = i + d + 2 + extra
    assert i > 2 * d and n >= a

    def bases(x):
        if d == 1:
            return F(C(x, i) * (C(i + 3, i) - 252), C(i + 3, i))
        return F(C(x, i) * C(x - i, d), C(x - i + d, d))

    assert bases(a) > 0 and all(
        bases(x) >= (x - a + 1) * bases(a) for x in range(a, n + 1)
    )
    return C(n, i) / bases(a)


def direct(i, d):
    """Condition on the hit pairs when the dimension bound is saturated."""
    assert 2 * d <= i

    def test(b, v):
        n = i + 127 - d + b
        total = F(0)
        for ell in range(d - b - v + 1):
            for m in range(v + 1):
                for k in range(b + 1):
                    hits = ell + m + k
                    total += (
                        C(d - b - v, ell)
                        * C(v, m)
                        * 2**m
                        * ordinary(i - hits, d - hits, n, m + k)
                    )
        return total

    return max(test(b, v) for b in range(2) for v in range(d - b + 1))


@cache
def one(i):
    return prod(F(128 + 2 * j, 3 + 2 * j) for j in range(i))


def basic(i):
    return F(C(127 + i, i), C(i + 2, i))


@cache
def polynomial(i):
    return basic(i) if i < 20 else min(full(i, 127 + i), basic(i))


@cache
def families(i):
    """Bounds for nonfull (or smaller) and arbitrary quotient families."""
    if i == 0:
        return F(1), F(1)
    u, m = families(i - 1)
    cost = basic(i)
    if i >= 3:
        cost = min(
            cost,
            max(
                ((i + 127 + d) * u + (d + 1) * (m - u)) / (i + 2 + d)
                for d in range(1, 129 - i)
            ),
        )
    return max(cost, m), max(cost, m, polynomial(i))


@cache
def coupled(i, s, d):
    assert 0 <= d <= 128 - i - s
    if not i:
        return F(1)
    if s == d == 0:
        return polynomial(i)

    def child(j):
        return max(
            one(i - 1),
            max(
                coupled(i - 1, a, b)
                for a in range(s + 1)
                for b in range(max(0, j - s + a), j + s - a + 1)
            ),
        )

    ordinary_cost = child(d)
    pair_cost = max(ordinary_cost, child(d - 1)) if d else ordinary_cost
    cost = ((i + 127 - d) * ordinary_cost + 2 * d * pair_cost) / (i + 2 + d)
    if s == 0 and d <= 9 and i >= 36:
        cost = min(cost, direct(i, d))
    return min(cost, families(i)[1])


def verify():
    assert A == 549453955 and B == 154095187621958656428822154526901524485
    assert 78 // (78 - 63) == 5
    other = max(one(64), rotated(78, 4), *(higher(78, r) for r in range(3, 6)))
    assert int(other) == 98993363740547951159109900174354978998
    assert max(rotated(73, 4), rotated(70, 8), higher(75, 4), basic(44)) < B
    assert int(families(45)[1]) == 104640366140954708233482780425842588831
    cap = max(other, families(45)[1], *(coupled(46, 0, d) for d in range(83)))
    assert int(cap) == 127087769625448625860633526064761504594 < B
    assert 1000 * cap < (1000 - 2 * 82) * B
    print("outside exceptional line", int(other), "q+z>=82 with q>=78", int(cap))
    for i, limits in enumerate(
        ((-1, 2, 3, 4, 5), (2, 4, 5, 6), (4, 5, 6), (5, 7), (7,)), 46
    ):
        for s, limit in enumerate(limits):
            low = 128 - i - s
            unsafe = [d for d in range(low + 1) if coupled(i, s, d) >= B]
            assert unsafe == list(range(limit + 1))
            assert all(low <= 81 and low - d >= 71 for d in unsafe)
        print(i, limits)
    assert 99 * B < coupled(50, 0, 0) < 100 * B


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
    exchanges()
