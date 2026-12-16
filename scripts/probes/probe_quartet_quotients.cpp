// SPDX-License-Identifier: MIT OR Apache-2.0
// Five-center tests for degree-7 projective quartet quotients in the second named field.
// Build with c++ -O3 -std=c++20 probe_quartet_quotients.cpp -o quartet
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using std::array;
using std::countr_zero;
using std::min;
using std::popcount;
using std::rotl;
using std::set;
using std::vector;
using Bits = std::uint64_t;
using Int = std::int64_t;
constexpr int N = 64;
constexpr int D = 16;
constexpr Int field = 2013265921;
#ifdef SECOND_FILTER
constexpr int prime = 1009;
#else
constexpr int prime = 257;
#endif
using Row = array<int, N>;
using Five = array<int, 5>;
using Datum = array<Bits, 3>;
int unit[N][D]{}, inverses[prime];
Int point[N], difference[N][N];
set<Datum> catalogue[11];
Int raw = 0, representatives = 0, tested = 0;

void require(bool b) {
    if (!b) throw std::runtime_error("quartet certificate mismatch");
}

Int power(Int a, Int b, Int p) {
    Int result = 1;
    for (; b; b /= 2, a = a*a % p) if (b % 2) result = result*a % p;
    return result;
}

void setup() {
    for (int i = 1; i < prime; ++i) {
        inverses[i] = int(power(i, prime - 2, prime));
        require(i*inverses[i] % prime == 1);
    }
    for (Int i = 2; i*i <= field; ++i) require(field % i != 0);
    for (int i = 0; i < N; ++i) point[i] = power(31, (field-1)/N*i, field);
    require(point[N/2] == field - 1);
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            difference[i][j] = (point[i] - point[j] + field) % field;
    for (int j = 1; j < N; ++j) {
        int s = j & -j;
        for (int h = 0; h < s; ++h) {
            int r = j/s + h*(N/s);
            ++unit[j][(min(r, N-r)-1)/2];
        }
    }
}

Bits permute(Bits m, int h) {
    Bits out = 0;
    for (; m; m &= m-1) out |= Bits(1) << (countr_zero(m)*h % N);
    return out;
}

template<class Op> void orbit(Datum t, Op action) {
    for (int h = 1; h < N; h += 2) {
        Bits p = permute(t[0],h), q = permute(t[1],h), r = permute(t[2],h);
        for (int i = 0; i < N; ++i)
            action(rotl(p,i), rotl(q,i), rotl(r,i));
    }
}

Int eval(Bits roots, int site) {
    Int v = 1;
    for (; roots; roots &= roots-1)
        v = v*difference[site][countr_zero(roots)] % field;
    return v;
}

Bits equal_values(Bits p, Bits q, int source) {
    Int a = eval(p, source), b = eval(q, source);
    require(a && b);
    Bits out = 0;
    for (Bits m = ~(p|q); m; m &= m-1) {
        int i = countr_zero(m);
        if ((eval(p,i)*b - eval(q,i)*a) % field == 0) out |= m & -m;
    }
    return out;
}

void filter(const Five& sites, const Row& v) {
    ++tested;
    Bits p = 0, q = 0;
    for (int i = 0; i < N; ++i) {
        int a = (v[i] + N*prime) % prime;
        if (a == 1) p |= Bits(1) << i;
        else if (a == prime-1) q |= Bits(1) << i;
        else if (a) return;
    }
    int k = popcount(p);
    if (k != popcount(q) || k < 5 || k > 10) return;
    Bits r = equal_values(p,q,0);
    for (int i : sites) if (!(r >> i & 1)) return;
    Datum best{p,q,r};
    orbit(best, [&](Bits a, Bits b, Bits c) {
        if (a > b) std::swap(a,b);
        best = min(best, Datum{a,b,c});
    });
    catalogue[k].insert(best);
}

// The free entries are digits in {0,1,-1}. The first nonzero one can be positive.
void visit(const Five& sites, const vector<Row>& basis, Row& v,
           std::size_t depth, bool signed_yet) {
    if (depth == basis.size()) {
        if (signed_yet) filter(sites, v);
        return;
    }
    visit(sites, basis, v, depth+1, signed_yet);
    for (int i = 0; i < N; ++i) v[i] += basis[depth][i];
    visit(sites, basis, v, depth+1, true);
    for (int i = 0; i < N; ++i) v[i] -= basis[depth][i];
    if (signed_yet) {
        for (int i = 0; i < N; ++i) v[i] -= basis[depth][i];
        visit(sites, basis, v, depth+1, true);
        for (int i = 0; i < N; ++i) v[i] += basis[depth][i];
    }
}

// Lexicographically first in the affine orbit of the five centers.
void solve(const Five& t) {
    ++raw;
    for (int x : t) for (int h = 1; h < N; h += 2) {
        Five u{};
        for (int i = 0; i < 5; ++i) u[i] = ((t[i]-x+N)*h) % N;
        std::sort(u.begin(),u.end());
        if (u < t) return;
    }
    ++representatives;
    constexpr int rows = D*4+6;
    array<Row,rows> a{};
    for (int i = 0; i < 5; ++i) a[i][t[i]] = 1;
    a[5].fill(1);
    for (int i = 1; i < 5; ++i) for (int j = 0; j < D; ++j)
        for (int k = 0; k < N; ++k)
            a[6+(i-1)*D+j][k] = (prime + unit[(k-t[i]+N)%N][j] - unit[k][j]) % prime;
    vector<int> piv, free;
    for (int col = 0; col < N; ++col) {
        int h = int(piv.size()), p = h;
        while (p < rows && !a[p][col]) ++p;
        if (p == rows) {
            free.push_back(col);
            continue;
        }
        std::swap(a[p],a[h]);
        int inv = inverses[a[h][col]];
        for (int j = col; j < N; ++j) a[h][j] = a[h][j]*inv % prime;
        for (int i = h+1; i < rows; ++i) if (a[i][col]) {
            int f = prime-a[i][col];
            for (int j = col; j < N; ++j)
                a[i][j] = (a[i][j] + f*a[h][j]) % prime;
        }
        piv.push_back(col);
    }
    vector<Row> basis;
    for (int i : free) {
        Row r{};
        r[i] = 1;
        for (int j = int(piv.size())-1; j >= 0; --j) {
            int d = 0;
            for (int k = piv[j]+1; k < N; ++k) d += a[j][k]*r[k];
            r[piv[j]] = (prime-d%prime) % prime;
        }
        basis.push_back(r);
    }
    Row v{};
    visit(t,basis,v,0,false);
}

bool even(Bits p) { return p == rotl(p, N/2); }

void census() {
    for (int h = 1; h < N; h *= 2)
        for (int i = h*2; i < N; i += h)
            for (int j = i+h; j < N; j += h)
                for (int k = j+h; k < N; k += h) solve({0,h,i,j,k});
    require(raw == 42264 && representatives == 4085);
    std::cout << "Five-site representatives " << representatives << ", vectors " << tested << '\n';
    for (int k = 5; k <= 10; ++k) {
        std::map<int,int> hist;
        int odd = 0;
        for (auto [p,q,r] : catalogue[k]) {
            ++hist[popcount(r)];
            int t = popcount(r);
            if (!even(p) || !even(q)) ++odd;
            if (k == 8 && t >= 6) require(even(p) && even(q));
            if (k == 9) require(t == 5);
        }
        std::cout << "Degree " << k << ", triples " << catalogue[k].size()
                  << ", asymmetric " << odd << ", tests";
        for (auto [t,count] : hist) std::cout << " " << t << "=" << count;
        std::cout << '\n';
    }
    require(catalogue[5].empty() && catalogue[7].empty());
}

template<class Op> void each_side(int m, int t, Op action) {
    for (auto [p,q,r] : catalogue[m]) if (popcount(r) >= t) {
        action(p,q,r);
        action(q,p,r);
    }
}

// At saturation two opposite tests use the same endpoint union.
void saturated(int delta) {
    // Degree 14 with six tests gives two even signatures. In degree 13 with five
    // tests the same conclusion would contradict the odd degree. Check the rest.
    int m = delta - 5;
    std::map<Bits,vector<Datum>> index;
    each_side(m,5,[&](Bits p, Bits q, Bits r) {
        if (!even(p) || !even(q)) index[p|q].push_back({p,q,r});
    });
    Int count = 0;
    each_side(m,5,[&](Bits a, Bits b, Bits t) {
        orbit({a,b,t},[&](Bits p, Bits q, Bits r) {
            auto it = index.find(p|q);
            if (it == index.end()) return;
            for (auto [u,v,z] : it->second) {
                if (popcount(p & u)>5 || popcount(q & u)>5 || popcount(z|r)<10) continue;
                ++count;
            }
        });
    });
    std::cout << "Saturated " << delta << ", compatible union candidates " << count << '\n';
    require(count == 0);
}

// Two exceptional roots in one face. The sets of five are disjoint inside a
// common union of 14 or 15 sites. Keep all minimizing transforms of that union.
void together(int delta) {
    std::map<Bits,set<Bits>> index;
    each_side(delta-4,5,[&](Bits, Bits q, Bits r) {
        for (Bits t = r; t; t = (t-1)&r) if (popcount(t) == 5) {
            Bits best = ~Bits(0);
            vector<Bits> choices;
            orbit({q|t,t,0},[&](Bits z, Bits s, Bits) {
                if (z < best) {
                    best = z;
                    choices.clear();
                }
                if (z == best) choices.push_back(s);
            });
            index[best].insert(choices.begin(),choices.end());
        }
    });
    Int count = 0;
    for (auto& [z,arr] : index)
        for (Bits b : arr) for (Bits c : arr)
            if (!(b&c) && (delta == 13 || arr.count(z^b^c))) ++count;
    std::cout << "Together " << delta << ", possible unions " << index.size()
              << ", compatible choices " << count << '\n';
    require(count == 0);
}

// Two different exceptional faces, with b matched tests on the chosen pair.
void apart(int delta, int b) {
    const int m = delta-b;
    std::map<Bits,set<Datum>> index;
    each_side(m,b,[&](Bits p, Bits q, Bits) {
        for (Bits a = p; a; a &= a-1) {
            Bits hole = a & -a, best = ~Bits(0);
            vector<Datum> choices;
            orbit({q,p^hole,hole},[&](Bits u, Bits v, Bits x) {
                if ((u|v)<best) {
                    best = u|v;
                    choices.clear();
                }
                if ((u|v) == best) {
                    choices.push_back({u,v,x});
                }
            });
            index[best].insert(choices.begin(),choices.end());
        }
    });
    Int count = 0;
    for (auto& [z,arr] : index) {
        (void)z;
        for (auto [u,v,x] : arr) for (auto [a,c,y] : arr) {
            if (x == y) continue;
            int t = popcount(v&c);
            if (t>4 || m-1-t>b || popcount(u&a)!=t+1) continue;
            ++count;
        }
    }
    std::cout << "Apart " << delta << " with b=" << b << ", reduced unions " << index.size()
              << ", compatible choices " << count << '\n';
    require(count == 0);
}

// Remaining (a,b,c)=(4,4,4) in degree 13. The five-test class has
// P=B C x, Q=B' C' y. Its opposite needs four further sites.
void fours() {
    Int count = 0, possible = 0;
    each_side(9,5,[&](Bits p, Bits q, Bits r) {
        for (Bits x = p; x; x &= x-1) for (Bits y = q; y; y &= y-1) {
            Bits u = p^(x & -x), v = q^(y & -y);
            for (Bits b = u; b; b = (b-1)&u) if (popcount(b) == 4)
                for (Bits c = v; c; c = (c-1)&v) if (popcount(c) == 4) {
                    ++count;
                    Bits first = b|c, second = (u^b)|(v^c);
                    Bits sites = ~(p|q|r);
                    Int top[N], bottom[N];
                    for (Bits f = sites; f; f &= f-1) {
                        int i = countr_zero(f);
                        top[i] = eval(first,i);
                        bottom[i] = eval(second,i);
                    }
                    for (Bits a = sites; popcount(a)>=4; a &= a-1) {
                        Int s = top[countr_zero(a)], t = bottom[countr_zero(a)];
                        int hits = 1;
                        for (Bits f = a&(a-1); f; f &= f-1) {
                            int j = countr_zero(f);
                            if ((top[j]*t-bottom[j]*s)%field == 0) ++hits;
                        }
                        if (hits>=4) {
                            ++possible;
                            break;
                        }
                    }
                }
        }
    });
    std::cout << "Four-site splits " << count << ", compatible choices " << possible << '\n';
    require(possible == 0);
}

void envelope() {
    int states = 0;
    for (int a = 0; a <= 7; ++a) for (int b = a; b <= 7; ++b) {
        const int delta = a+b;
        for (int v = 0; v <= 2*delta; ++v) for (int r = 0; r <= 2*v; ++r) {
            if (delta>=13 && (v==0 || (v==1 && r==2))) continue;
            for (Int s : {Int(1)<<24, Int(1)<<25}) {
                // A piecewise linear envelope in G. Both nearest integers to
                // the crossing are included, as are the endpoints.
                Int hi = (8-b)*s, cut = (16-delta-r)*s/2;
                for (Int g : {Int(1),hi,cut,cut+1}) {
                    if (g<1 || g>hi) continue;
                    Int det=(16-delta)*s-2*g;
                    Int gain=min(det,r*s);
                    if (r==1 && delta==14) gain=min(gain,(8-a)*s-g);
                    Int upper = (2*delta-v)*s + 3*(g-1) + det + gain;
                    require(upper<=30*s-3);
                }
                ++states;
            }
        }
    }
    constexpr Int n=Int(1)<<30;
    const Int s=n/64, t=n/32;
    constexpr Int q_allowance = 209715200, e_allowance = 11983725;
    const Int eq = 33*t/2-1, ee = 81*s/2-1, tq = n-eq, te = n-ee;
    require(3*(eq+1)+eq/2+1+q_allowance==2*n);
    require(3*(ee+1)+ee/7+1+e_allowance==2*n);
    require(2*(ee+1)+2*(ee/2+1)+e_allowance<=2*n);
    require(4*(tq-1)>n+30*t-3);
    require(4*(te+1)-9>n+30*s-3 && 4*te-6>n+30*s-3);
    Int middle = 3*(ee+1)+1+ee/4-(te-6-2*(8*s-1));
    Int quarter = 4*n-3*((16*(tq-1)-12*(8*t-1)+5)/6);
    Int eighth = 4*n-3*(3*(te-6)-3*(8*s-1));
    require(middle==2082471939 && middle+e_allowance<=2*n);
    require(quarter==1744830457 && quarter+q_allowance<=2*n);
    require(eighth==1954545700 && eighth+e_allowance<=2*n);
    std::cout << "Envelope rows " << states << '\n';
}
}

int main(int argc, char**) {
    if (argc != 1) {
        std::cerr << "usage: probe_quartet_quotients (no arguments)\n";
        return 2;
    }
    std::cout << std::unitbuf;
    setup();
    census();
    saturated(13);
    saturated(14);
    together(13);
    together(14);
    apart(13,5);
    apart(14,5);
    apart(14,6);
    fours();
    envelope();
    std::cout << "All complete-face tests passed.\n";
}
