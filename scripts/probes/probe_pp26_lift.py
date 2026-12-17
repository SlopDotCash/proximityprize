#!/usr/bin/env python3
"""Exact coefficient-specialization certificates for cyclic split-locator spans.

Python standard library; the exhaustive search uses a C++17/GMP kernel compiled
in /tmp. No floating point, random sampling, or probable-prime tests. See
../../docs/research/proximity-gap/pp26-lift.md for the precise restricted theorem.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import subprocess
import tempfile
import time

PRIMES = (365375409332725729550921208179070755120141565953,
          730750818665451459101842416358141509841924915201)
GENERATORS = (3, 37)
# Predecessor factorizations also used by probe_mu128_unit_ellipsoid.py.
FACTORS = {
    10455338053: {2: 2, 3: 2, 223: 1, 829: 1, 1571: 1},
    379484152867: {2: 1, 3: 2, 7: 1, 13: 1, 31: 1, 7473397: 1},
    202172094073993: {2: 3, 3: 1, 7: 1, 462983: 1, 2599243: 1},
    462478642316479903: {2: 1, 3: 1, 479: 1, 15391: 1, 10455338053: 1},
    45154452767952660479: {2: 1, 59494517: 1, 379484152867: 1},
    90308905535905320959: {2: 1, 45154452767952660479: 1},
    PRIMES[0]: {2: 36, 7: 3, 26407: 1, 279991: 1, 4533259: 1,
                462478642316479903: 1},
    PRIMES[1]: {2: 30, 3: 1, 5: 2, 7: 1, 71: 1,
                202172094073993: 1, 90308905535905320959: 1},
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@lru_cache(None)
def certify_prime(p):
    if p not in FACTORS:
        require(2 <= p < 10**8, 'unlisted large primality input')
        require(all(p % d for d in range(2, isqrt(p) + 1)), 'composite leaf')
        return
    fs = FACTORS[p]
    require(prod(q**e for q, e in fs.items()) == p - 1, 'factorization')
    for q in fs:
        certify_prime(q)
    for a in range(2, 10000):
        if pow(a, p - 1, p) == 1 and all(
                gcd(pow(a, (p - 1)//q, p) - 1, p) == 1 for q in fs):
            return
    raise AssertionError('no full-predecessor Lucas witness')


def cyclotomic_zero(exponents, j, n):
    c = Counter(sum(s) % n for s in combinations(exponents, j))
    return all(c[x] == c[x+n//2] for x in set(k % (n//2) for k in c))


def small_oracle(n, d, p, z):
    """Independent direct enumeration of *all* normalized d-subsets."""
    roots = [pow(z, a, p) for a in range(n)]
    counts = Counter()
    for tail in combinations(range(1, n), d-1):
        exps = (0, *tail)
        for j in (1, 2):
            value = sum(prod(roots[a] for a in t)
                        for t in combinations(exps, j)) % p
            if value == 0:
                counts[f'e{j}'] += 1
                if not cyclotomic_zero(exps, j, n):
                    counts['bad'] += 1
    if d == 4:
        for b, c in combinations(range(1, n), 2):
            if (1 + roots[b] + roots[c]) % p == 0:
                counts['basezero'] += 1
                if not cyclotomic_zero((0, b, c), 1, n):
                    counts['bad'] += 1
    else:
        for b, c, e in combinations(range(1, n), 3):
            exps = (0, b, c, e)
            v1 = sum(roots[a] for a in exps) % p
            v2 = sum(roots[a]*roots[b] for a, b in combinations(exps, 2)) % p
            if v1 == 0:
                counts['basezero'] += 1
                if not cyclotomic_zero(exps, 1, n):
                    counts['bad'] += 1
                if v2 == 0:
                    counts['bothzero'] += 1
    return [counts[k] for k in ('e1', 'e2', 'basezero', 'bothzero', 'bad')]


KERNEL = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using Z=mpz_class;
using Key=std::array<mp_limb_t,3>;
struct Hash {
  size_t operator()(const Key& k) const {
    uint64_t h=0x9e3779b97f4a7c15ULL;
    for(auto x:k) { x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
      x^=x>>27; x*=0x94d049bb133111ebULL; x^=x>>31;
      h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); }
    return h;
  }
};
Key key(const Z& a) {
  return {mpz_getlimbn(a.get_mpz_t(),0),mpz_getlimbn(a.get_mpz_t(),1),
          mpz_getlimbn(a.get_mpz_t(),2)};
}
struct Entry { Z den,num,pre; std::array<int,4> exps; };
int main(int argc,char** argv) {
 try {
  if(argc!=5) throw std::runtime_error("arguments: N degree prime root");
  int n=std::stoi(argv[1]), d=std::stoi(argv[2]);
  Z p(argv[3]), z(argv[4]);
  if(n<8 || (n&(n-1)) || (d!=4 && d!=5) || GMP_NUMB_BITS!=64 ||
     mpz_sizeinbase(p.get_mpz_t(),2)>192)
    throw std::runtime_error("unsupported exact arithmetic bounds");
  std::vector<Z> roots(n); roots[0]=1;
  std::unordered_map<Key,int,Hash> index; index.reserve(2*n);
  for(int i=1;i<n;++i) roots[i]=(roots[i-1]*z)%p;
  for(int i=0;i<n;++i)
    if(!index.emplace(key(roots[i]),i).second) throw std::runtime_error("root order");
  if(roots[n/2]!=p-1 || (roots.back()*z)%p!=1)
    throw std::runtime_error("root order");
  uint64_t e1=0,e2=0,basezero=0,bothzero=0,bad=0,tested=0;
  auto zero=[&](const std::array<int,4>& a,int len,int last,int j) {
    std::array<int,10> terms{}; int m=0;
    std::array<int,5> b{};
    for(int i=0;i<len;++i) b[i]=a[i];
    if(last>=0) b[len++]=last;
    if(j==1) for(int i=0;i<len;++i) terms[m++]=b[i]%n;
    if(j==2) for(int i=0;i<len;++i) for(int k=i+1;k<len;++k)
      terms[m++]=(b[i]+b[k])%n;
    std::array<int,10> labels{}, coeff{}; int used=0;
    for(int i=0;i<m;++i) {
      int label=terms[i]%(n/2), sign=terms[i]<n/2?1:-1, k=0;
      while(k<used && labels[k]!=label) ++k;
      if(k==used) {labels[used]=label; coeff[used++]=0;}
      coeff[k]+=sign;
    }
    for(int i=0;i<used;++i) if(coeff[i]) return false;
    return true;
  };
  auto failure=[&](const std::array<int,4>& a,int len,int last,int j) {
    ++bad;
    if(bad<=3) {
      std::cerr<<"nonlifting e"<<j<<" support";
      for(int i=0;i<len;++i) std::cerr<<' '<<a[i];
      if(last>=0) std::cerr<<' '<<last;
      std::cerr<<'\n';
    }
  };
  auto locate=[&](const Z& x) {
    auto it=index.find(key(x)); return it==index.end()?-1:it->second;
  };
  constexpr size_t BLOCK=4096;
  std::vector<Entry> batch(BLOCK); size_t size=0;
  Z accum, inv, value, temp;
  auto flush=[&]() {
    if(!size) return;
    accum=1;
    for(size_t i=0;i<size;++i) {
      batch[i].pre=accum;
      accum=(accum*batch[i].den)%p;
    }
    if(!mpz_invert(inv.get_mpz_t(),accum.get_mpz_t(),p.get_mpz_t()))
      throw std::runtime_error("nonunit denominator");
    for(size_t r=size;r>0;--r) {
      auto& b=batch[r-1];
      value=(inv*b.pre)%p;
      inv=(inv*b.den)%p;
      value=(value*b.num)%p;
      if(value!=0) value=p-value;
      int last=locate(value);
      if(last>b.exps[d-2]) {
        ++e2;
        if(!zero(b.exps,d-1,last,2)) failure(b.exps,d-1,last,2);
      }
    }
    size=0;
  };
  auto process=[&](const Z& den,const Z& num,const std::array<int,4>& exps) {
    ++tested;
    value=den==0?Z(0):p-den;
    int last=locate(value);
    if(last>exps[d-2]) {
      ++e1;
      if(!zero(exps,d-1,last,1)) failure(exps,d-1,last,1);
    }
    if(den==0) {
      ++basezero;
      bool b1=zero(exps,d-1,-1,1);
      if(!b1) failure(exps,d-1,-1,1);
      if(num==0) {
        ++bothzero;
        // The exceptional chart has every remaining root as a solution.
        for(int t=exps[d-2]+1;t<n;++t) {
          ++e2;
          if(!zero(exps,d-1,t,2)) failure(exps,d-1,t,2);
        }
      }
    } else {
      auto& b=batch[size++]; b.den=den; b.num=num; b.exps=exps;
      if(size==BLOCK) flush();
    }
  };
  Z den,num,bc1,bc2;
  for(int b=1;b<n;++b) {
    for(int c=b+1;c<n;++c) {
      bc1=(1+roots[b]+roots[c])%p;
      bc2=(roots[b]+roots[c]+roots[b]*roots[c])%p;
      if(d==4) process(bc1,bc2,{0,b,c,0});
      else for(int t=c+1;t<n;++t) {
        den=(bc1+roots[t])%p;
        num=(bc2+bc1*roots[t])%p;
        process(den,num,{0,b,c,t});
      }
    }
  }
  flush();
  std::cout<<e1<<' '<<e2<<' '<<basezero<<' '<<bothzero<<' '<<bad<<' '<<tested<<'\n';
 } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 2;}
}
'''


def compile_kernel(directory):
    source = Path(directory)/'coefficient_search.cpp'
    binary = Path(directory)/'coefficient_search'
    source.write_text(KERNEL)
    subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                    str(source), '-lgmpxx', '-lgmp', '-o', str(binary)], check=True)
    return binary


def run_kernel(binary, n, d, p, z):
    start = time.monotonic()
    process = subprocess.run([str(binary), str(n), str(d), str(p), str(z)],
                             text=True, capture_output=True, check=True)
    fields = list(map(int, process.stdout.split()))
    require(len(fields) == 6, 'kernel output shape')
    require(fields[-1] == comb(n-1, d-2), 'complete prefix count')
    if process.stderr:
        print(process.stderr.rstrip(), flush=True)
    print(f'N={n} d={d} p={p}: {fields}; seconds={time.monotonic()-start:.2f}', flush=True)
    return fields[:-1]


def controls(binary):
    for n, p, z in [(8, 17, 2), (16, 17, 3), (16, 97, 8), (16, 193, 3)]:
        certify_prime(p)
        if pow(z, n//2, p) != p-1:
            z = next(pow(a, (p-1)//n, p) for a in range(2,p)
                     if pow(pow(a, (p-1)//n,p), n//2,p) == p-1)
        for d in (4, 5):
            got = run_kernel(binary, n, d, p, z)
            expected = small_oracle(n, d, p, z)
            require(got == expected, f'independent all-support oracle: {got} != {expected}')
    print('Independent exhaustive small controls passed, including exceptional primes.', flush=True)



def determinant(a):
    """Fraction-free determinant, independent of the diagonalizing operations."""
    a = [row[:] for row in a]
    sign, previous = 1, 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        value = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                numerator = value*a[i][j]-a[i][k]*a[k][j]
                require(numerator % previous == 0, 'Bareiss exact division')
                a[i][j] = numerator//previous
            a[i][k] = 0
        previous = value
    return sign*a[-1][-1]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def diagonalize(original):
    """Integral diagonal equivalence; divisibility of successive entries is unneeded."""
    a = [row[:] for row in original]
    m, n = len(a), len(a[0])
    u = [[int(i == j) for j in range(m)] for i in range(m)]
    v = [[int(i == j) for j in range(n)] for i in range(n)]

    def row_add(i, j, q):
        a[i] = [x+q*y for x, y in zip(a[i], a[j])]
        u[i] = [x+q*y for x, y in zip(u[i], u[j])]

    def column_add(i, j, q):
        for matrix in (a, v):
            for row in matrix:
                row[i] += q*row[j]

    def row_swap(i, j):
        a[i], a[j] = a[j], a[i]
        u[i], u[j] = u[j], u[i]

    def column_swap(i, j):
        for matrix in (a, v):
            for row in matrix:
                row[i], row[j] = row[j], row[i]

    k = 0
    while k < min(m, n):
        entries = [(abs(a[i][j]), i, j) for i in range(k, m)
                   for j in range(k, n) if a[i][j]]
        if not entries:
            break
        _, i, j = min(entries)
        row_swap(k, i)
        column_swap(k, j)
        while True:
            for i in range(k+1, m):
                if a[i][k]:
                    row_add(i, k, -(a[i][k]//a[k][k]))
                    if a[i][k]:
                        row_swap(i, k)
                    break
            else:
                for j in range(k+1, n):
                    if a[k][j]:
                        column_add(j, k, -(a[k][j]//a[k][k]))
                        if a[k][j]:
                            column_swap(j, k)
                        break
                else:
                    break
        if a[k][k] < 0:
            row_add(k, k, -2)
        k += 1
    require(abs(determinant(u)) == abs(determinant(v)) == 1, 'unimodular matrices')
    require(multiply(multiply(u, original), v) == a, 'U A V identity')
    require(all(a[i][j] == 0 for i in range(m) for j in range(n) if i != j),
            'diagonal form')
    return a, u, v, k


def pairings(items):
    if not items:
        yield []
        return
    for i in range(1, len(items)):
        for rest in pairings(items[1:i]+items[i+1:]):
            yield [(items[0], items[i]), *rest]


def quintic_classification():
    """Symbolic certificate at every N=2^nu >= 4, never a sample in N.

    Constants are multiples of N/4 and free slopes are exact integers.
    Every nonduplicate solution contains a full coset of the fourth roots.
    """
    statistics = Counter()
    charts = consistent = 0
    for pairing in pairings(list(combinations(range(5), 2))):
        a = [[int(x in e)-int(x in f) for x in range(1, 5)] for e, f in pairing]
        diagonal, u, v, rank = diagonalize(a)
        ds = tuple(diagonal[i][i] for i in range(rank))
        statistics[ds] += 1
        require(all(s in (1, 2, 5) for s in ds), 'symbolic dyadic solver diagonal')
        if any(sum(row) % 2 for row in u[rank:]):
            continue
        consistent += 1
        # rhs_i=(N/2)*sum(U_i); these are all solutions, as fractions of N/4.
        choices = [[sum(u[i]) % 2, sum(u[i]) % 2 + 2] if s == 2
                   else [2*(sum(u[i]) % 2)] for i, s in enumerate(ds)]
        for y in product(*choices):
            constants = [0] + [sum(v[i][j]*y[j] for j in range(rank)) % 4
                               for i in range(4)]
            slopes = [(0,)*(4-rank)] + [tuple(v[i][j] for j in range(rank, 4))
                                       for i in range(4)]
            if len(set(zip(constants, slopes))) < 5:
                continue  # two roots are identically equal for every free parameter
            charts += 1
            require(any(len({slopes[i] for i in subset}) == 1 and
                        {constants[i] for i in subset} == {0, 1, 2, 3}
                        for subset in combinations(range(5), 4)), 'fourth-root coset')
    require(sum(statistics.values()) == 945 and charts == 60 and
            statistics == Counter({(1, 1, 1, 2): 360, (1, 1, 1, 1): 354,
                                   (1, 1, 1): 180, (1, 1, 2): 45,
                                   (1, 1, 1, 5): 6}), 'matching coverage')
    print(f'All-order quintic classification: 945 matchings, {consistent} consistent '
          f'patterns, {charts} nonduplicate symbolic charts.', flush=True)


def cyclotomic_norm(a):
    """Norm from Z[z]/(z^h+1), h a power of two, via successive quadratic norms."""
    if len(a) == 1:
        return a[0]
    even, odd = a[::2], a[1::2]
    m = len(even)
    result = [0]*m
    for i in range(m):
        for j in range(m):
            k = i+j
            result[k % m] += (1 if k < m else -1)*even[i]*even[j]
            k += 1
            result[k % m] -= (1 if k < m else -1)*odd[i]*odd[j]
    return cyclotomic_norm(result)


def trial_factors(n):
    factors = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            factors.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        factors.append(n)
    return factors


def exceptional_primes():
    expected = {2: set(), 3: {3, 7, 17}, 4: {7, 17, 97},
                5: {3, 7, 17, 23, 97, 113, 193, 241, 401, 433, 673}}
    for d in range(2, 6):
        primes, maximum = set(), 0
        for tail in combinations(range(1, 16), d-1):
            for j in range(1, d//2+1):
                c = Counter(sum(t) % 16 for t in combinations((0, *tail), j))
                a = [c[k]-c[k+8] for k in range(8)]
                value = abs(cyclotomic_norm(a))
                # Independently check the norm as an 8 by 8 multiplication determinant.
                matrix = [[(a[(r-col) % 8] if r >= col else -a[(r-col) % 8])
                           for col in range(8)] for r in range(8)]
                require(abs(determinant(matrix)) == value, 'independent norm check')
                maximum = max(maximum, value)
                if value:
                    primes.update(set(trial_factors(value))-{2})
        require(primes == expected[d], 'complete exceptional-prime census')
        print(f'N=16 d={d}: odd exceptional primes {sorted(primes)}; '
              f'maximum coefficient norm {maximum}', flush=True)



def rank_mod(matrix, p):
    a = [row[:] for row in matrix]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((r for r in range(rank, len(a)) if a[r][col] % p), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, p)
        a[rank] = [v*inv % p for v in a[rank]]
        for r in range(rank+1, len(a)):
            scalar = a[r][col]
            a[r] = [(v-scalar*w) % p for v, w in zip(a[r], a[rank])]
        rank += 1
        if rank == len(a):
            break
    return rank


def orbit_regressions():
    n, p, z = 8, 65537, pow(3, 65536//8, 65537)
    certify_prime(p)
    roots = [pow(z, i, p) for i in range(n)]
    require(len(set(roots)) == n, 'small orbit root order')
    checked = 0
    for d in range(2, 6):
        for tail in combinations(range(1, n), d-1):
            exps = (0, *tail)
            coefficients = [sum(prod(roots[i] for i in t)
                                for t in combinations(exps, j)) % p
                            for j in range(d+1)]
            orbit = [[v*pow(roots[t], j, p) % p for j, v in enumerate(coefficients)]
                     for t in range(n)]
            require(rank_mod(orbit, p) == sum(v != 0 for v in coefficients),
                    'full cyclic orbit rank by independent elimination')
            for translations in combinations(range(n), 3):
                r = rank_mod([orbit[t] for t in translations], p)
                if d == 5:
                    expected = 2 if coefficients[2] == 0 and len(
                        {4*t % n for t in translations}) == 1 else 3
                    require(r == expected, 'all quintic three-translate ranks')
                supports = [{(a+t) % n for a in exps} for t in translations]
                if any(supports[i] & supports[j] for i, j in combinations(range(3), 2)):
                    continue
                if d == 4:
                    coset = len({a % (n//4) for a in exps}) == 1
                    require((r == 2) == coset, 'quartic disjoint-translate classification')
                if d in (3, 5):
                    require(r == 3, 'disjoint odd-degree translated locators')
                checked += 1
    # Nonvacuous disjoint quartic tests require a larger grid than eight.
    n = 16
    z = pow(3, 65536//n, p)
    require(pow(z, n//2, p) == p-1, 'larger control root order')
    roots = [pow(z, i, p) for i in range(n)]
    for exps in [(0, 4, 8, 12), (0, 1, 8, 9), (0, 1, 2, 9), (0, 1, 2, 3)]:
        coefficients = [sum(prod(roots[i] for i in t)
                            for t in combinations(exps, j)) % p for j in range(5)]
        for translations in combinations(range(n), 3):
            supports = [{(a+t) % n for a in exps} for t in translations]
            if any(supports[i] & supports[j] for i, j in combinations(range(3), 2)):
                continue
            matrix = [[v*pow(roots[t], j, p) % p for j, v in enumerate(coefficients)]
                      for t in translations]
            require((rank_mod(matrix, p) == 2) == (exps == (0, 4, 8, 12)),
                    'nonvacuous quartic triple test')
            checked += 1
    n = 32
    z = pow(3, 65536//n, p)
    require(pow(z, n//2, p) == p-1, 'larger control root order')
    roots = [pow(z, i, p) for i in range(n)]
    quintic_disjoint = 0
    for exps in [(0, 8, 16, 24, 1), (0, 1, 2, 3, 4)]:
        coefficients = [sum(prod(roots[i] for i in t)
                            for t in combinations(exps, j)) % p for j in range(6)]
        require(all(coefficients[j] for j in (0, 1, 4, 5)), 'quintic base coordinates')
        for translations in combinations(range(n), 3):
            matrix = [[v*pow(roots[t], j, p) % p for j, v in enumerate(coefficients)]
                      for t in translations]
            rank = rank_mod(matrix, p)
            expected = 2 if coefficients[2] == 0 and len(
                {4*t % n for t in translations}) == 1 else 3
            require(rank == expected, 'nonvacuous quintic triple rank test')
            supports = [{(a+t) % n for a in exps} for t in translations]
            if any(supports[i] & supports[j] for i, j in combinations(range(3), 2)):
                continue
            require(rank == 3, 'nonvacuous quintic disjoint triple test')
            checked += 1
            quintic_disjoint += 1
    require(quintic_disjoint > 0, 'nonempty quintic disjoint-translate controls')
    require(checked > 0, 'nonempty disjoint-translate controls')
    for indices, expected in [([0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5]),
                              ([0, 1, 4, 5], [1, 2, 3, 4, 5, 2, 1])]:
        hilbert = [sum(not any(a >= j and degree-a >= 5-j for j in indices)
                       for a in range(degree+1)) for degree in range(9)]
        require(hilbert == expected+[0]*(9-len(expected)), 'quintic Hilbert functions')
    require(2*(comb(32767, 2)+comb(2047, 3)) == 3928573952, 'total prefix count')
    require(comb(32768, 4) == 48029600424386560 and
            comb(2048, 5) == 298776463304704, 'covered support counts')
    require([p//2**128 for p in PRIMES] == [2**30, 2**31], 'production budgets')
    for order, degree in [(16384, 4), (1024, 5), (32768, 4), (2048, 5)]:
        h = 2**30//order
        require(order*h == 2**30 and degree*h < 2**26, 'production degree bounds')
    print(f'Direct cyclic-rank, Hilbert-function and production arithmetic checks passed; '
          f'{checked} disjoint-translate controls.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--order', type=int, help='one dyadic order instead of full certificate')
    parser.add_argument('--degree', type=int, choices=(4, 5), default=4)
    parser.add_argument('--field', type=int, choices=(1, 2), help='one named field')
    parser.add_argument('--controls-only', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='pp26-lift-', dir='/tmp') as directory:
        binary = compile_kernel(directory)
        print('Small controls include deliberate nonlifting examples.', flush=True)
        controls(binary)
        quintic_classification()
        exceptional_primes()
        orbit_regressions()
        if args.controls_only:
            return
        jobs = [(args.order, args.degree)] if args.order else [(32768, 4), (2048, 5)]
        for f in ([args.field-1] if args.field else [0, 1]):
            p = PRIMES[f]
            certify_prime(p)
            for n, d in jobs:
                require(n >= 8 and n & (n-1) == 0 and (p-1) % n == 0, 'dyadic order')
                z = pow(GENERATORS[f], (p-1)//n, p)
                require(pow(z, n//2, p) == p-1, 'primitive root')
                result = run_kernel(binary, n, d, p, z)
                require(result[-1] == 0, 'nonlifting coefficient found')
                if d == 4:
                    require(result[:4] == [n//2-1, n-3, 0, 0],
                            'quartic characteristic-zero count')
                else:
                    require(result[:4] == [0, 5*(n-4)//4, n//2-1, 1],
                            'quintic characteristic-zero count')
        print('All requested coefficient specialization certificates passed.', flush=True)


if __name__ == '__main__':
    main()
