#!/usr/bin/env python3
"""Exact characteristic reduction for cubic MCA on sixteen roots.

All 108,360 local configurations, every ratio collision prime, and each
matching profile. See sixteen-cubic-rank-ideals.md for the written reduction.
"""

import sys

sys.dont_write_bytecode = True
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from flint import fmpz_poly, fmpz_mod_poly_ctx, fq_default_ctx
from sympy import factorint
import probe_sixteen_cubic_matching_prices as old

from probe_sixteen_cubic_triangle import ROOTS, ONE, sub, mul, norm

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

CPP = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Integer = mpz_class;
using R = array<int64_t,8>;
using Row = array<R,4>;

R add(R a, R b, int sign=1) {
  for (int i=0;i<8;i++) a[i]+=sign*b[i];
  return a;
}
R mul(R a, R b) {
  R c{};
  for (int i=0;i<8;i++) for (int j=0;j<8;j++)
    c[(i+j)%8]+=(i+j<8 ? 1 : -1)*a[i]*b[j];
  return c;
}
R determinant(const vector<Row>& rows) {
  R answer{};
  array<int,4> p{0,1,2,3};
  do {
    int sign=1;
    for (int i=0;i<4;i++) for (int j=i+1;j<4;j++)
      if (p[i]>p[j]) sign=-sign;
    R term{};
    term[0]=sign;
    for (int i=0;i<4;i++) term=mul(term,rows[i][p[i]]);
    answer=add(answer,term);
  } while (next_permutation(p.begin(),p.end()));
  return answer;
}
R laplace(const vector<Row>& rows) {
  R answer{};
  for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) {
    int k=-1,l=-1;
    for (int t=0;t<4;t++) if (t!=i && t!=j) {
      if (k<0) k=t; else l=t;
    }
    auto a=add(mul(rows[0][i],rows[1][j]),mul(rows[0][j],rows[1][i]),-1);
    auto b=add(mul(rows[2][k],rows[3][l]),mul(rows[2][l],rows[3][k]),-1);
    answer=add(answer,mul(a,b),(i+j)%2 ? 1 : -1);
  }
  return answer;
}
vector<Integer> multiply(vector<Integer> a, vector<Integer> b) {
  int n=a.size();
  vector<Integer> c(n);
  for (int i=0;i<n;i++) for (int j=0;j<n;j++)
    c[(i+j)%n]+=(i+j<n ? 1 : -1)*a[i]*b[j];
  return c;
}
Integer norm(R r) {
  vector<Integer> a;
  for (int64_t value : r) a.emplace_back(to_string(value));
  while (a.size()>1) {
    int n=a.size()/2;
    vector<Integer> even(n),odd(n);
    for (int i=0;i<n;i++) {even[i]=a[2*i]; odd[i]=a[2*i+1];}
    auto ee=multiply(even,even), oo=multiply(odd,odd);
    a.resize(n);
    a[0]=ee[0]+oo[n-1];
    for (int i=1;i<n;i++) a[i]=ee[i]-oo[i-1];
  }
  return abs(a[0]);
}
Integer gcd(Integer a, Integer b) {
  while (b!=0) {Integer c=a%b; a=b; b=c;}
  return a;
}
int main() {
  int nr,nf;
  cin>>nr>>nf;
  vector<int> supports(nr);
  for (auto& s:supports) cin>>s;
  vector<array<int,8>> families(nf);
  for (auto& f:families) for (auto& t:f) cin>>t;
  array<R,16> roots{};
  for (int i=0;i<16;i++) roots[i][i%8]=(i<8 ? 1 : -1);
  map<R,int> ids;
  vector<pair<R,Integer>> values;
  map<Integer,int> histogram;
  int checked=0,minors=0;
  for (int support:supports) {
    vector<int> sites;
    for (int i=0;i<16;i++) if (support>>i&1) sites.push_back(i);
    assert(sites.size()==8);
    array<Row,256> rows{};
    for (int t=0;t<256;t++) if (__builtin_popcount(unsigned(t))==3) {
      vector<int> five;
      for (int i=0;i<8;i++) if (!(t>>i&1)) five.push_back(i);
      for (int k=0;k<5;k++) if (five[k]>=4) {
        R v{};
        v[0]=k%2 ? -1 : 1;
        for (int a=0;a<5;a++) for (int b=a+1;b<5;b++) if (a!=k && b!=k)
          v=mul(v,add(roots[sites[five[b]]],roots[sites[five[a]]],-1));
        rows[t][five[k]-4]=v;
      }
    }
    for (int fi=0;fi<nf;fi++) {
      cout<<"C "<<support<<' '<<fi;
      Integer g=0;
      for (int a=0;a<8;a++) for (int b=a+1;b<8;b++)
      for (int c=b+1;c<8;c++) for (int d=c+1;d<8;d++) {
        if (g==1) continue;
        vector<Row> rs{rows[families[fi][a]],rows[families[fi][b]],
                       rows[families[fi][c]],rows[families[fi][d]]};
        R value=determinant(rs);
        assert(value==laplace(rs));
        // Each cofactor has l1 norm<=64. Both determinant formulas have
        // intermediate l1 norms below 2^29, so int64 arithmetic cannot overflow.
        Integer n=norm(value);
        minors++;
        if (n==0) continue;
        if (!ids.count(value)) {
          ids[value]=values.size();
          values.push_back({value,n});
        }
        cout<<' '<<ids[value];
        while (n%2==0) n/=2;
        g=gcd(g,n);
      }
      histogram[g]++;
      checked++;
      cout<<" : "<<g<<'\n';
    }
  }
  assert(checked==108360 && minors==181497 && values.size()==74770);
  for (auto [r,n]:values) {
    cout<<"D";
    for (auto v:r) cout<<' '<<v;
    cout<<" : "<<n<<'\n';
  }
  for (auto [v,c]:histogram) cerr<<"GCD "<<v<<' '<<c<<'\n';
}
"""


def transform(mask, a, b):
    return sum(1 << ((a * i + b) % 16) for i in range(16) if mask >> i & 1)


def rank_ideals():
    families = old.eight_packings()
    supports = [
        s
        for s in old.representatives(8)
        if s == min(transform(s, a, b) for a in range(1, 16, 2) for b in range(16))
    ]
    assert len(supports) == 129
    # The complete affine-odd orbit cover is checked, not inferred from its size.
    cover = {transform(s, a, b) for s in supports for a in range(1, 16, 2) for b in range(16)}
    assert len(cover) == 12870
    payload = f"{len(supports)} {len(families)}\n" + " ".join(map(str, supports)) + "\n"
    payload += "\n".join(" ".join(map(str, f)) for f in families) + "\n"
    with tempfile.TemporaryDirectory(prefix="sixteen-ideals-", dir="/tmp") as tmp:
        src, exe = Path(tmp) / "rank.cpp", Path(tmp) / "rank"
        src.write_text(CPP)
        subprocess.run(
            ["g++", "-O3", "-std=c++17", str(src), "-o", str(exe), "-lgmpxx", "-lgmp"], check=True
        )
        result = subprocess.run(
            [str(exe)], input=payload, text=True, capture_output=True, check=True
        )
    cases, norms = [], []
    phi = fmpz_poly([1] + [0] * 7 + [1])
    for line in result.stdout.splitlines():
        left, right = line.split(" : ")
        fields = left.split()
        if fields[0] == "C":
            cases.append((list(map(int, fields[1:])), int(right)))
        else:
            coefficients = list(map(int, fields[1:]))
            # Independent resultant, rather than the C++ relative-norm tower.
            n = abs(int(fmpz_poly(coefficients).resultant(phi)))
            assert n == int(right) and n > 0
            while n % 2 == 0:
                n //= 2
            norms.append(n)
    hist, exceptional, seen = Counter(), [], set()
    for indices, claimed in cases:
        support, family = indices[:2]
        assert support in supports and 0 <= family < 840
        assert (support, family) not in seen
        seen.add((support, family))
        g = 0
        for i in indices[2:]:
            assert 0 <= i < len(norms)
            g = gcd(g, norms[i])
        assert g == claimed
        hist[g] += 1
        if g != 1:
            exceptional.append((support, family, g))
    assert len(cases) == 108360 and len(norms) == 74770
    assert hist == {1: 108358, 6561: 2}
    assert exceptional == [(21845, 154, 6561), (21845, 306, 6561)]
    print(
        "rank ideals:108360 cases;181497 minors;74770 independent resultants; odd gcds",
        dict(hist),
        flush=True,
    )


def ratio_exceptions():
    """Every unordered endpoint pair reduces to (0,1),(0,2),(0,4),(0,8).

    Norms are Galois invariant. Two triples sharing two points cannot collide:
    cancelling the common factors leaves an injective Mobius transformation.
    """
    ns = Counter()
    phi = fmpz_poly([1] + [0] * 7 + [1])
    checked = {}
    for b in (1, 2, 4, 8):
        triples = list(combinations([i for i in range(16) if i not in (0, b)], 3))
        products = {}
        for t in triples:
            a, c = ONE, ONE
            for i in t:
                a = mul(a, sub(ROOTS[0], ROOTS[i]))
                c = mul(c, sub(ROOTS[b], ROOTS[i]))
            products[t] = a, c
        for t, u in combinations(triples, 2):
            if len(set(t) & set(u)) >= 2:
                continue
            a, c = products[t]
            d, e = products[u]
            value = sub(mul(a, e), mul(c, d))
            if value not in checked:
                n = norm(value)
                assert n == abs(int(fmpz_poly(list(value)).resultant(phi)))
                checked[value] = n
            n = checked[value]
            if n:
                while n % 2 == 0:
                    n //= 2
                ns[n] += 1
    assert len(ns) == 104 and sum(ns.values()) == 238298
    primes = set()
    for n in ns:
        fs = {int(p): int(e) for p, e in factorint(n).items()}
        assert prod(p**e for p, e in fs.items()) == n
        for p in fs:
            assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
        primes.update(fs)
    assert len(primes) == 84 and max(primes) == 4513
    print("ratio norms:104 odd types,84 possible collision primes, maximum4513", flush=True)
    return sorted(primes)


@lru_cache(None)
def finite_field(p):
    # Fix the SAME polynomial and root for locator prices and restriction ranks.
    phi = fmpz_mod_poly_ctx(p)([1] + [0] * 7 + [1])
    factors = phi.factor()[1]
    assert all(e == 1 for f, e in factors)
    m = min((f for f, e in factors), key=lambda f: tuple(map(int, f.coeffs())))
    F = fq_default_ctx(modulus=m)
    z = F.gen() if m.degree() > 1 else F(-m[0])
    assert z**8 == -F(1) and z**16 == F(1)
    return F, z


def field_weights(p, cores):
    if p == 65537:
        xs = old.XS
    else:
        F, z = finite_field(p)
        xs = [z**i for i in range(16)]
        modulus = min(
            (f for f, e in fmpz_mod_poly_ctx(p)([1] + [0] * 7 + [1]).factor()[1]),
            key=lambda f: tuple(map(int, f.coeffs())),
        )
        degree = modulus.degree()
        coefficients = tuple(map(int, modulus.coeffs()))

        def key_of(value):
            cs = list(map(int, value.to_list()))
            return tuple(cs + [0] * (degree - len(cs)))

        one = (1,) + (0,) * (degree - 1)

        def multiply(a, b):
            # Independent ordinary integer convolution and monic reduction.
            c = [0] * (2 * degree - 1)
            for i in range(degree):
                for j in range(degree):
                    c[i + j] += a[i] * b[j]
            for k in range(2 * degree - 2, degree - 1, -1):
                v = c[k] % p
                for j in range(degree):
                    c[k - degree + j] -= v * coefficients[j]
            return tuple(v % p for v in c[:degree])

        def power(a, n):
            v = one
            while n:
                if n & 1:
                    v = multiply(v, a)
                a = multiply(a, a)
                n //= 2
            return v

        gen = (0, 1) + (0,) * (degree - 2) if degree > 1 else ((-coefficients[0]) % p,)
        exact_xs = [power(gen, i) for i in range(16)]
        assert exact_xs == [key_of(x) for x in xs]
        chords, inverses = {}, {}
        for i in range(16):
            for j in range(16):
                if i != j:
                    chord = tuple((a - b) % p for a, b in zip(exact_xs[i], exact_xs[j]))
                    chords[i, j] = chord
                    if chord not in inverses:
                        inverse = power(chord, p**degree - 2)
                        assert multiply(chord, inverse) == one
                        inverses[chord] = inverse
    ratios = {}
    for a, b in combinations(range(16), 2):
        rr = {
            i: (
                (xs[a] - xs[i]) * pow(xs[b] - xs[i], -1, p) % p
                if p == 65537
                else (xs[a] - xs[i]) / (xs[b] - xs[i])
            )
            for i in range(16)
            if i not in (a, b)
        }
        if p != 65537:
            exact_rr = {i: multiply(chords[a, i], inverses[chords[b, i]]) for i in rr}
            assert all(key_of(rr[i]) == exact_rr[i] for i in rr)
        ids, encoded = {}, {}
        for t in combinations(rr, 3):
            value = rr[t[0]] * rr[t[1]] * rr[t[2]]
            key = value % p if p == 65537 else key_of(value)
            if p != 65537:
                assert key == multiply(multiply(exact_rr[t[0]], exact_rr[t[1]]), exact_rr[t[2]])
            if key not in ids:
                ids[key] = len(ids)
            encoded[sum(1 << i for i in t)] = ids[key]
        ratios[a, b] = encoded
    answer = {}
    for c in cores:
        ts = [sum(1 << i for i in t) for t in combinations([i for i in range(16) if c >> i & 1], 3)]
        outside = [i for i in range(16) if not c >> i & 1]
        answer[c] = {
            pair: max(Counter(ratios[pair][t] for t in ts).values())
            for pair in combinations(outside, 2)
        }
    return answer


EDGES = list(combinations(range(10), 2))
EDGE_INDEX = {e: i for i, e in enumerate(EDGES)}
MATCHINGS = np.array(
    [[EDGE_INDEX[e] for e in m] for m in old.perfect_matchings(tuple(range(10)))], dtype=np.int64
)
assert MATCHINGS.shape == (945, 5)


def profile(weights):
    # Exact small signed integers only: maximum entry is 20, all sums at most 100.
    values = np.array(list(weights.values()), dtype=np.int64)[MATCHINGS]
    return tuple(np.max(np.cumsum(np.sort(values, axis=1)[:, ::-1], axis=1), axis=0).tolist())


def check_matching_profiles(weights):
    profiles = [profile(ww) for ww in weights.values()]
    maxima = tuple(map(max, zip(*profiles)))
    return maxima


COLLISION_PRIMES = (
    3,
    5,
    7,
    17,
    23,
    31,
    41,
    47,
    79,
    97,
    113,
    127,
    191,
    193,
    223,
    239,
    241,
    257,
    271,
    337,
    353,
    367,
    383,
    401,
    431,
    433,
    449,
    463,
    479,
    577,
    593,
    607,
    641,
    673,
    719,
    751,
    769,
    863,
    881,
    911,
    929,
    977,
    991,
    1009,
    1039,
    1087,
    1103,
    1151,
    1153,
    1201,
    1217,
    1231,
    1249,
    1279,
    1297,
    1327,
    1361,
    1409,
    1423,
    1471,
    1487,
    1553,
    1567,
    1583,
    1601,
    1697,
    1759,
    1777,
    1823,
    1873,
    1889,
    1951,
    2081,
    2111,
    2143,
    2207,
    2273,
    2287,
    2399,
    2687,
    2879,
    3391,
    3407,
    4513,
)


def budget_window():
    for p in COLLISION_PRIMES:
        q = 1
        while q < 62 * 2**128:
            q *= p
        assert q >= 71 * 2**128
    print("No listed characteristic has field budget 62 through 70", flush=True)


def main():
    rank_ideals()
    assert tuple(ratio_exceptions()) == COLLISION_PRIMES
    cores = old.representatives(6)
    exceptions = {
        3: (4, 7, 10, 13, 16),
        7: (4, 8, 11, 14, 17),
        17: (4, 8, 12, 16, 20),
        31: (4, 7, 10, 13, 16),
    }
    assert len(cores) == 280
    for p in (*COLLISION_PRIMES, 65537):
        tab = field_weights(p, cores)
        assert check_matching_profiles(tab) == exceptions.get(p, (4, 7, 10, 13, 15))
    budget_window()
    old.kernel_and_mass()
    old.conditioners()
    print("PASS: 84 characteristics, reference field and 280 core orbits each")
    print("Written M8 <= 68 outside 3, 7, 17, 31. The finite replay is separate from Lean.")


if __name__ == "__main__":
    main()
