#!/usr/bin/env python3
"""Exact classification of seven full five-hit cubics on eight of sixteen roots.

Exclusion guard: characteristic zero or p^|<p,-1> mod16| > 2^160.
Existence of both templates: every odd characteristic. The finite census and
transfer are written mathematics, not an end-to-end Lean classification.
All C++ products are reduced before multiplication; no floating point is used.
"""

import sys

sys.dont_write_bytecode = True
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as Q
from math import comb, isqrt, lcm
import subprocess
import tempfile
from sympy import Symbol, resultant, factorint
from flint import fmpz_mat, fmpq_mat
from probe_sixteen_cubic_triangle import ZERO, ONE, ROOTS, add, sub, mul, norm
from probe_sixteen_cubic_extra import scale
from probe_sixteen_cubic_double_extra import interpolate_eight
import probe_sixteen_cubic_matching_prices as old

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

CPP = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int P=65537;
using Row=array<int,4>;
int mod(int64_t x) {x%=P; if(x<0)x+=P; return int(x);}
int power(int a,int b) {
  int v=1;
  for(;b;b>>=1,a=mod(int64_t(a)*a)) {
    if(b&1)v=mod(int64_t(v)*a);
  }
  return v;
}
int determinant(const vector<Row>& a) {
  // Independent Laplace expansion through complementary two-column minors.
  int ans=0;
  for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
    int k=-1,l=-1; for(int t=0;t<4;t++) if(t!=i&&t!=j) {if(k<0)k=t;else l=t;}
    int u=mod(int64_t(a[0][i])*a[1][j]-int64_t(a[0][j])*a[1][i]);
    int v=mod(int64_t(a[2][k])*a[3][l]-int64_t(a[2][l])*a[3][k]);
    ans=mod(ans+int64_t((i+j)%2 ? 1 : -1)*u*v);
  }
  return ans;
}
int main() {
  int nr,nf,z;cin>>nr>>nf>>z;
  vector<int> supports(nr);for(int& s:supports)cin>>s;
  vector<array<int,7>> families(nf);for(auto& f:families)for(int& t:f)cin>>t;
  vector<int> inverse(P);inverse[1]=1;
  for(int i=2;i<P;i++)inverse[i]=mod(-int64_t(P/i)*inverse[P%i]);
  for(int i=1;i<P;i++)assert(mod(int64_t(i)*inverse[i])==1);
  int xs[16];for(int i=0;i<16;i++)xs[i]=power(z,i);
  uint64_t checked=0,rank3=0;
  for(int support:supports) {
    vector<int> x;for(int i=0;i<16;i++)if(support>>i&1)x.push_back(xs[i]);
    array<Row,256> rows{};
    for(int t=0;t<256;t++)if(__builtin_popcount(unsigned(t))==3) {
      vector<int> five;for(int i=0;i<8;i++)if(!(t>>i&1))five.push_back(i);
      for(int j=0;j<5;j++)if(five[j]>=4) {
        int v=j%2 ? P-1 : 1;
        for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a!=j&&b!=j)
          v=mod(int64_t(v)*(x[five[b]]-x[five[a]]));
        rows[t][five[j]-4]=v;
      }
    }
    for(int f=0;f<nf;f++) {
      array<Row,4> basis{};array<bool,4> used{};vector<Row> selected;
      for(int t:families[f]) {
        Row r=rows[t];
        for(int j=0;j<4;j++)if(r[j]) {
          if(used[j]) {int v=r[j];for(int k=j;k<4;k++)r[k]=mod(r[k]-int64_t(v)*basis[j][k]);}
          else {int v=inverse[r[j]];for(int k=j;k<4;k++)r[k]=mod(int64_t(r[k])*v);
            basis[j]=r;used[j]=true;selected.push_back(rows[t]);break;}
        }
        if(selected.size()==4)break;
      }
      checked++;
      if(selected.size()==4)assert(determinant(selected)!=0);
      else {assert(selected.size()==3);rank3++;cout<<support<<' '<<f<<'\n';}
    }
  }
  cerr<<"rank tests "<<checked<<"; rank-three cases "<<rank3<<'\n';
  assert(checked==9715200 && rank3==10);
}
"""


def seven_packings():
    """Complete recursion, independently reproduced as four S8 orbits."""
    triples = [sum(1 << i for i in t) for t in combinations(range(8), 3)]
    adjacent = [
        sum(1 << j for j in range(i + 1, 56) if (t & triples[j]).bit_count() <= 1)
        for i, t in enumerate(triples)
    ]
    families = []

    def visit(candidates, chosen):
        if len(chosen) == 7:
            families.append(tuple(triples[i] for i in chosen))
            return
        while candidates:
            if candidates.bit_count() < 7 - len(chosen):
                return
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            visit(candidates & adjacent[i], chosen + [i])

    visit((1 << 56) - 1, [])
    assert len(families) == 22080
    canonical = {tuple(sorted(f)) for f in families}
    remaining = set(canonical)
    sizes = []
    while remaining:
        seed = min(remaining)
        orbit = set()
        for perm in permutations(range(8)):
            transform = {t: sum(1 << perm[i] for i in range(8) if t >> i & 1) for t in seed}
            orbit.add(tuple(sorted(transform.values())))
        assert orbit <= canonical
        assert orbit <= remaining
        sizes.append(len(orbit))
        remaining -= orbit
    assert sorted(sizes) == [240, 5040, 6720, 10080]
    print("seven-packings:22080; independent S8 orbits", sorted(sizes), flush=True)
    return families


def rank_census(families):
    supports = old.representatives(8)
    assert len(supports) == 440
    payload = f"{len(supports)} {len(families)} {old.Z}\n"
    payload += " ".join(map(str, supports)) + "\n"
    payload += "\n".join(" ".join(map(str, f)) for f in families) + "\n"
    with tempfile.TemporaryDirectory(prefix="seven-rigidity-", dir="/tmp") as folder:
        source, binary = Path(folder) / "rank.cpp", Path(folder) / "rank"
        source.write_text(CPP)
        subprocess.run(
            ["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", str(source), "-o", str(binary)],
            check=True,
        )
        result = subprocess.run(
            [str(binary)], input=payload, text=True, capture_output=True, check=True
        )
    print(result.stderr.strip(), flush=True)
    found = [
        (int(s), families[int(i)]) for s, i in (line.split() for line in result.stdout.splitlines())
    ]
    assert Counter(s for s, _ in found) == {3615: 1, 9645: 1, 21845: 8}
    return found


def det3(a):
    result = ZERO
    for perm in permutations(range(3)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        value = ONE
        for i in range(3):
            value = mul(value, a[i][perm[i]])
        result = add(result, scale(sign, value))
    return result


def integral_rigidity(found):
    """Rank-three equalities and unit minors, independently of modular rank."""
    x = Symbol("x")
    unit_norms = set()
    for support, family in found:
        sites = [i for i in range(16) if support >> i & 1]
        rows = []
        for triple in family:
            five = [i for i in range(8) if not triple >> i & 1]
            row = [ZERO] * 4
            for pos, i in enumerate(five):
                if i < 4:
                    continue
                value = scale((-1) ** pos, ONE)
                for a, b in combinations([j for j in five if j != i], 2):
                    value = mul(value, sub(ROOTS[sites[b]], ROOTS[sites[a]]))
                row[i - 4] = value
            rows.append(row)
        for indices in combinations(range(7), 3):
            rs = [rows[i] for i in indices]
            kernel = [
                scale((-1) ** j, det3([[r[k] for k in range(4) if k != j] for r in rs]))
                for j in range(4)
            ]
            if any(v != ZERO for v in kernel):
                break
        assert all(
            v == 0
            for r in rows
            for v in tuple(sum(mul(a, b)[j] for a, b in zip(r, kernel)) for j in range(8))
        )
        for value in kernel:
            if value == ZERO:
                continue
            n = norm(value)
            assert n > 0 and n & (n - 1) == 0
            assert n == abs(int(resultant(sum(c * x**i for i, c in enumerate(value)), x**8 + 1, x)))
            unit_norms.add(n)
    print(
        "all ten kernels exact; nonzero pivot-cofactor norms are powers of two:",
        sorted(n.bit_length() - 1 for n in unit_norms),
        flush=True,
    )


def templates():
    first = {i: ZERO for i in (0, 1, 2, 3, 4, 9, 10, 11)}
    first.update({9: scale(-1, ROOTS[5]), 10: sub(ROOTS[1], ROOTS[4]), 11: ONE})
    second = {i: ZERO for i in range(0, 16, 2)}
    second.update({0: scale(-1, ROOTS[2]), 2: scale(-1, add(ROOTS[4], ROOTS[6])), 4: ONE})
    return first, second


def template_census(data):
    word = [data.get(i, ZERO) for i in range(16)]
    full, differences = set(), set()
    for anchors in combinations(data, 4):
        values = interpolate_eight(word, anchors)
        residuals = {i: sub(scale(8, word[i]), values[i]) for i in data}
        full.add(tuple(i for i, v in residuals.items() if v == ZERO))
        differences.update(v for v in residuals.values() if v != ZERO)
    five = [sum(1 << i for i in s) for s in full if len(s) == 5]
    assert len(five) == 7 and max(map(len, full)) == 5
    x = Symbol("x")
    for value in differences:
        n = norm(value)
        assert n > 0 and n & (n - 1) == 0 and n <= 2**32
        assert n == abs(int(resultant(sum(c * x**i for i, c in enumerate(value)), x**8 + 1, x)))
    # A second census uses independent prime-field Lagrange interpolation.
    for p, primitive in ((17, 3), (97, 8), (65537, old.Z)):
        assert pow(primitive, 8, p) == p - 1
        xs = [pow(primitive, i, p) for i in range(16)]
        values = {
            i: sum(c * pow(primitive, j, p) for j, c in enumerate(v)) % p for i, v in data.items()
        }
        actual = set()
        for anchors in combinations(data, 4):
            hit = 0
            for i in data:
                value = 0
                for a in anchors:
                    term = values[a]
                    for b in anchors:
                        if b != a:
                            term = term * (xs[i] - xs[b]) * pow(xs[a] - xs[b], -1, p) % p
                    value = (value + term) % p
                if value == values[i]:
                    hit |= 1 << i
            if hit.bit_count() >= 5:
                actual.add(hit)
        assert actual == set(five)
    return tuple(sorted(five))


def symmetry_and_count(found, template_families):
    def transform(mask, a, b):
        return sum(1 << ((a * i + b) % 16) for i in range(16) if mask >> i & 1)

    expected = set()
    orbit_sizes = []
    for data, five in zip(templates(), template_families):
        support = sum(1 << i for i in data)
        orbit = {
            (transform(support, a, b), tuple(sorted(transform(c, a, b) for c in five)))
            for a in range(1, 16, 2)
            for b in range(16)
        }
        orbit_sizes.append(len(orbit))
        expected |= orbit
    assert orbit_sizes == [32, 16] and len(expected) == 48
    actual = set()
    for support, family in found:
        sites = [i for i in range(16) if support >> i & 1]
        five = [sum(1 << sites[i] for i in range(8) if not t >> i & 1) for t in family]
        actual |= {
            (transform(support, a, b), tuple(sorted(transform(c, a, b) for c in five)))
            for a in (1, 15)
            for b in range(16)
        }
    assert actual == expected
    distribution = Counter(s for s, _ in actual)
    assert Counter(distribution.values()) == {1: 32, 8: 2}
    assert len(distribution) == 34
    assert 12870 - 34 == 12836
    assert 32 ** (4 * 8) == 2**160  # unchanged nonzero-minor transfer height
    print(
        "complete classification:48 word lines,34 supports; template orbits32+16;12836 shapes excluded"
    )
    return sorted(actual)


def integer_determinant(matrix):
    """Independent signed Bareiss elimination, with exact division assertions."""
    a = [row[:] for row in reversed(matrix)]
    n, previous, sign = len(a), 1, (-1) ** (len(a) * (len(a) - 1) // 2)
    for k in range(n - 1):
        pivot = next((j for j in range(k, n) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        value = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[i][j] * value - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = value
    return sign * a[-1][-1]


def coexistence(vertices):
    """Every graph-compatible quartet has at most one global noncubic mode."""

    def compatible(v, w):
        s, a = v
        t, b = w
        common = s & t
        size = common.bit_count()
        if size <= 3:
            return True
        if size >= 6:
            return False
        if size == 5:
            return common in a and common in b
        return not any(common & c == common for c in a + b)

    adjacent = [
        sum(1 << j for j, w in enumerate(vertices) if i != j and compatible(v, w))
        for i, v in enumerate(vertices)
    ]
    assert Counter(a.bit_count() for a in adjacent) == {16: 48}
    quartets = []

    def visit(candidates, chosen):
        if len(chosen) == 4:
            quartets.append(tuple(chosen))
            return
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            visit(candidates & adjacent[i], chosen + [i])

    visit((1 << 48) - 1, [])
    direct = [
        cc
        for cc in combinations(range(48), 4)
        if all(adjacent[i] >> j & 1 for i, j in combinations(cc, 2))
    ]
    assert direct == quartets and len(quartets) == 128
    assert all(
        not (adjacent[a] & adjacent[b] & adjacent[c] & adjacent[d]) for a, b, c, d in quartets
    )

    def cofactor_row(core):
        five = [i for i in range(16) if core >> i & 1]
        row = [ZERO] * 12
        for pos, i in enumerate(five):
            if i < 4:
                continue
            value = scale((-1) ** pos, ONE)
            for a, b in combinations([j for j in five if j != i], 2):
                value = mul(value, sub(ROOTS[b], ROOTS[a]))
            row[i - 4] = value
        return row

    rows = [[cofactor_row(c) for c in five] for _, five in vertices]
    prime_factors, norm_sizes = set(), []
    for cc in quartets:
        basis, selected, pivots = {}, [], []
        for row in sum((rows[i] for i in cc), []):
            vector = [sum(c * pow(old.Z, j, old.P) for j, c in enumerate(a)) % old.P for a in row]
            for i in range(12):
                if not vector[i]:
                    continue
                if i in basis:
                    value = vector[i]
                    vector = [(a - value * b) % old.P for a, b in zip(vector, basis[i])]
                else:
                    inverse = pow(vector[i], -1, old.P)
                    basis[i] = [a * inverse % old.P for a in vector]
                    selected.append(row)
                    pivots.append(i)
                    break
            if len(basis) == 11:
                break
        assert len(basis) == 11
        # Multiplication by the 11x11 cyclotomic minor on the Z-basis
        # 1,z,...,z^7. Its integer determinant is exactly the norm.
        matrix = [[0] * 88 for _ in range(88)]
        for i, row in enumerate(selected):
            for j, k in enumerate(pivots):
                for a in range(8):
                    for b in range(8):
                        matrix[8 * i + (a + b) % 8][8 * j + b] = row[k][a] * (
                            1 if a + b < 8 else -1
                        )
        determinant = int(fmpz_mat(matrix).det())
        assert determinant != 0
        assert determinant == integer_determinant(matrix)
        n = abs(determinant)
        norm_sizes.append(n.bit_length())
        odd = n
        while odd % 2 == 0:
            odd //= 2
        factors = factorint(odd)
        product = 1
        for p, exponent in factors.items():
            p, exponent = int(p), int(exponent)
            # Exact trial division; no probable-prime or floating-point test.
            assert p >= 3 and all(p % d for d in range(2, 1 + isqrt(p)))
            product *= p**exponent
            prime_factors.add(p)
        assert product == odd
    assert prime_factors == {
        3,
        7,
        17,
        31,
        47,
        79,
        97,
        113,
        127,
        191,
        193,
        223,
        257,
        577,
        607,
        641,
        929,
        1151,
        1231,
        1249,
        2719,
        2879,
        5903,
    }
    assert max(prime_factors) ** 8 < 2**160
    print(
        "coexistence:384 edges;128 quartets;128 nonzero 11-minors; independent integer determinants"
    )
    print(
        "quartet norm bits",
        min(norm_sizes),
        max(norm_sizes),
        "; odd prime factors",
        sorted(prime_factors),
    )
    print("at most THREE exceptional selected supports; same characteristic guard")


def sharp_three(vertices):
    """Construct three exceptional FULL supports on distinct actual bad labels."""
    chosen = [vertices[i] for i in (0, 6, 40)]
    assert [s for s, _ in chosen] == [3615, 14460, 50055]
    assert len({c for _, fs in chosen for c in fs}) == 21
    rows = []
    for _, five_sets in chosen:
        for core in five_sets:
            five = [i for i in range(16) if core >> i & 1]
            row = [ZERO] * 12
            for pos, i in enumerate(five):
                if i < 4:
                    continue
                value = scale((-1) ** pos, ONE)
                for a, b in combinations([j for j in five if j != i], 2):
                    value = mul(value, sub(ROOTS[b], ROOTS[a]))
                row[i - 4] = value
            rows.append(row)
    basis, selected, pivots = {}, [], []
    for row in rows:
        vector = [sum(c * pow(old.Z, j, old.P) for j, c in enumerate(a)) % old.P for a in row]
        for i in range(12):
            if not vector[i]:
                continue
            if i in basis:
                value = vector[i]
                vector = [(a - value * b) % old.P for a, b in zip(vector, basis[i])]
            else:
                inverse = pow(vector[i], -1, old.P)
                basis[i] = [a * inverse % old.P for a in vector]
                selected.append(row)
                pivots.append(i)
                break
    assert len(basis) == 9
    free = [i for i in range(12) if i not in pivots]
    matrix, right = [[0] * 72 for _ in range(72)], [[0] * 3 for _ in range(72)]
    for i, row in enumerate(selected):
        for j, k in enumerate(pivots):
            for a in range(8):
                for b in range(8):
                    matrix[8 * i + (a + b) % 8][8 * j + b] = row[k][a] * (1 if a + b < 8 else -1)
        for j, k in enumerate(free):
            for a in range(8):
                right[8 * i + a][j] = -row[k][a]
    solution = fmpq_mat(matrix).solve(fmpq_mat(right))
    denominator = lcm(*(int(v.q) for row in solution.tolist() for v in row))
    assert denominator == 2
    words = []
    for j in range(3):
        word = [ZERO] * 16
        word[free[j] + 4] = scale(denominator, ONE)
        for i, k in enumerate(pivots):
            word[k + 4] = tuple(int(solution[8 * i + a, j] * denominator) for a in range(8))
        # Independently verify ALL original equations, not only the solved square block.
        assert all(
            sum(mul(row[k], word[k + 4])[a] for k in range(12)) == 0
            for row in rows
            for a in range(8)
        )
        words.append(word)
    u = [
        tuple(sum((j + 1) * words[j][i][a] for j in range(3)) for a in range(8)) for i in range(16)
    ]
    v = [
        tuple(sum((2 * j + 3) * words[j][i][a] for j in range(3)) for a in range(8))
        for i in range(16)
    ]
    labels, nonzero = [], []
    for support, five_sets in chosen:
        sites = [i for i in range(16) if support >> i & 1]
        fu, fv = interpolate_eight(u, sites[:4]), interpolate_eight(v, sites[:4])
        du = [sub(scale(8, x), y) for x, y in zip(u, fu)]
        dv = [sub(scale(8, x), y) for x, y in zip(v, fv)]
        j = next(i for i in sites if du[i] != ZERO or dv[i] != ZERO)
        a, b = dv[j], scale(-1, du[j])
        labels.append((a, b))
        nonzero.append(a if a != ZERO else b)
        residuals = [add(mul(a, du[i]), mul(b, dv[i])) for i in range(16)]
        assert sum(1 << i for i, r in enumerate(residuals) if r == ZERO) == support
        nonzero.extend(r for r in residuals if r != ZERO)
        for core in five_sets:
            anchors = [i for i in range(16) if core >> i & 1][:4]
            hu, hv = interpolate_eight(u, anchors), interpolate_eight(v, anchors)
            assert (
                sum(
                    1 << i for i in range(16) if hu[i] == scale(8, u[i]) and hv[i] == scale(8, v[i])
                )
                == core
            )
    nonzero.extend(sub(mul(a, d), mul(b, c)) for (a, b), (c, d) in combinations(labels, 2))
    assert len(nonzero) == 30
    primes, x = set(), Symbol("x")
    for value in nonzero:
        n = norm(value)
        assert n > 0 and n == abs(
            int(resultant(sum(c * x**i for i, c in enumerate(value)), x**8 + 1, x))
        )
        product = 1
        for p, exponent in factorint(n).items():
            p, exponent = int(p), int(exponent)
            assert all(p % d for d in range(2, 1 + isqrt(p)))
            product *= p**exponent
            primes.add(p)
        assert product == n
    assert primes == {2, 3, 17, 97, 113, 241, 337, 433, 641, 769, 929, 25537, 30497, 129793, 247649}
    assert max(primes) ** 8 < 2**160
    print("sharp THREE:explicit received pair;3 distinct labels with full8supports;21 full5heads")
    print("30 independent resultant checks;witness exceptional primes", sorted(primes))


def no_six_prices():
    def price(t):
        return Q(3 * (t - 1) * (t - 2) * (t - 4), 16)

    for t in range(9):
        assert price(t) == 1 + Q(177, 26) * Q(t - 4, 4) + 14 * Q(
            15 * t * t - 120 * t + 224, 224
        ) + Q(126, 13) * Q((t - 4) * (13 * t * t - 104 * t + 168), 672)
    assert all(price(t) <= 0 for t in range(5)) and price(5) > 0
    ordinary, extra = Q(117, 2), Q(9, 2)
    assert price(8) + 12 * price(5) == ordinary
    assert price(8) + 14 * price(5) == ordinary + extra
    diagonals = {}
    for m in range(9, 17):
        diagonal = sum(
            (
                Q(comb(8, t) * comb(m - 8, 8 - t), comb(m, 8)) * price(t)
                for t in range(max(0, 16 - m), 9)
            ),
            Q(0),
        )
        # Independent literal eight-subset averaging against a fixed eight-mark.
        literal = sum(
            (price(len(set(s) & set(range(8)))) for s in combinations(range(m), 8)), Q(0)
        ) / comb(m, 8)
        assert diagonal == literal
        count = 16
        assert diagonal + count * price(5) <= ordinary
        diagonals[m] = diagonal
    assert 59**2 - 59 * ordinary - 3 * extra == 16
    assert 2 * 59 > ordinary
    print("no-six-core sector:all full lengths8..16, energy<=(117M+27)/2, hence M<=58")


def main():
    families = seven_packings()
    found = rank_census(families)
    integral_rigidity(found)
    five = [template_census(data) for data in templates()]
    vertices = symmetry_and_count(found, five)
    coexistence(vertices)
    sharp_three(vertices)
    no_six_prices()
    print("PASS: classification under p^b>2^160; both local templates in every odd characteristic")


if __name__ == "__main__":
    main()
