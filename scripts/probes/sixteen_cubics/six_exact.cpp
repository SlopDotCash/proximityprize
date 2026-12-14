// SPDX-License-Identifier: MIT OR Apache-2.0
// Six agreements for cubics on a 16-point smooth grid.
// See docs/research/proximity-gap/six-hit-census.md for the coverage argument.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
#include <iostream>
#include <cstdint>
#include <chrono>
#include <charconv>
#include <string_view>
#include <set>
#include <map>
#include <string>
#include <numeric>
#ifdef _MSC_VER
using __uint128_t = unsigned __int128;
#endif
#include "field128.hpp"
namespace {
using namespace std;

// A mask uses bit i for the site z^i. A row is indexed by those exponents.
using Y = array<F, 16>;
inline int pop(int m) {
    return __builtin_popcount(unsigned(m));
}
inline int fst(int m) {
    assert(m);
    return __builtin_ctz(unsigned(m));
}
inline int bit(int i) {
    return 1 << i;
}
constexpr int full = 65535;
int first4(int m) {
    assert(pop(m) >= 4);
    int a = m & -m;
    m -= a;
    int b = m & -m;
    m -= b;
    int c = m & -m;
    m -= c;
    return a | b | c | (m & -m);
}
template <class Func> inline void each(int m, Func f) {
    for (; m; m &= m - 1)
        f(fst(m));
}
template <class Func> inline void subsets(int m, int k, Func f) {
    if (pop(m) < k)
        return;
    for (int t = m; t; t = (t - 1) & m)
        if (pop(t) == k)
            f(t);
}
F X[16], I[16][16], L[65536][16];
struct alignas(16) Rule {
    array<int, 4> v;
    alignas(16) array<array<F, 4>, 16> a;
    F eval(const Y &y, int j) const {
        return add(add(mul(a[j][0], y[v[0]]), mul(a[j][1], y[v[1]])),
                   add(mul(a[j][2], y[v[2]]), mul(a[j][3], y[v[3]])));
    }
};
int ri[65536];
Rule rules[1820];
int nx = 0;
const Rule &rule(int m) {
    return rules[ri[first4(m)]];
}
void init() {
    F z = power(5, (p - 1) / 16);
    assert(power(z, 8) == p - 1);
    for (int i = 0; i < 16; i++)
        X[i] = power(z, i);
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            if (i != j) {
                I[i][j] = power(sub(X[i], X[j]), p - 2);
                assert(mul(I[i][j], sub(X[i], X[j])) == 1);
            }
    for (int m = 0; m <= full; m++)
        if (pop(m) == 3) {
            for (int i = 0; i < 16; i++) {
                F v = 1;
                each(m, [&](int j) { v = mul(v, sub(X[i], X[j])); });
                L[m][i] = v;
            }
        }
    for (int m = 0; m <= full; m++)
        if (pop(m) == 4) {
            ri[m] = nx;
            auto &r = rules[nx++];
            int k = 0;
            each(m, [&](int i) {
                r.v[k] = i;
                F w = 1;
                each(m ^ bit(i), [&](int j) { w = mul(w, I[i][j]); });
                for (int t = 0; t < 16; t++)
                    r.a[t][k] = mul(L[m ^ bit(i)][t], w);
                k++;
            });
        }
    assert(nx == 1820);
}
struct Edge {
    int r, a, b;
};
int perm(int m, int a, int b) {
    int t = 0;
    each(m, [&](int i) { t |= bit((a * i + b) & 15); });
    return t;
}
// If two six-sets have three common sites, subtract the first cubic
// and scale the difference to its monic locator on the common triple.
// The order-128 affine action on exponents permits one pair per orbit.
vector<Edge> edge_orbits() {
    vector<Edge> out;
    for (int r = 1; r <= full; r++)
        if (pop(r) == 3) {
            vector<pair<int, int>> fix;
            bool least = true;
            for (int a = 1; a < 16; a += 2)
                for (int b = 0; b < 16; b++) {
                    int t = perm(r, a, b);
                    if (t < r)
                        least = false;
                    if (t == r)
                        fix.emplace_back(a, b);
                }
            if (!least)
                continue;
            subsets(full ^ r, 3, [&](int A) {
                subsets(full ^ r ^ A, 3, [&](int B) {
                    if (A > B)
                        return;
                    for (auto [a, b] : fix) {
                        int u = perm(A, a, b), v = perm(B, a, b);
                        if (min(u, v) < A || (min(u, v) == A && max(u, v) < B))
                            return;
                    }
                    out.push_back({r, A, B});
                });
            });
        }
    return out;
}
struct alignas(16) Candidate {
    int m;
    alignas(16) Y y;
};
using Table = array<Candidate, 126>;

// Interpolate on all four old points, keeping each distinct word once.
// The last two rows are reserved for the normalized anchor cubics.
int table(Edge e, Table &data) {
    auto [R, A, B] = e;
    int u = R | A | B;
    int n = 0;
    alignas(16) Y y{};
    each(B, [&](int j) { y[j] = L[R][j]; });
    subsets(u, 4, [&](int q) {
        if (!(q & B) || !(q & A))
            return;
        auto &line = data[n];
        const auto &t = rule(q);
        int m = q;
        each(u ^ q, [&](int i) {
            if (t.eval(y, i) == y[i])
                m |= bit(i);
        });
        if (first4(m) != q)
            return;
        assert(pop(m) <= 6);
        line.m = m;
        for (int i = 0; i < 16; i++)
            line.y[i] = t.eval(y, i);
        n++;
    });
    data[n].m = R | A;
    data[n++].y.fill(0);
    data[n].m = R | B;
    for (int j = 0; j < 16; j++)
        data[n].y[j] = L[R][j];
    n++;
    return n;
}
auto start = chrono::steady_clock::now();
double tm() {
    return chrono::duration<double>(chrono::steady_clock::now() - start).count();
}

using U32 = uint32_t;

long long total11 = 0, flag11 = 0, hist11[20] = {}, stage[21] = {};
long long passes[17][101] = {};
using Vect = array<U32, 16>;
U32 mix(F a) {
    return U32(a ^ (a >> 64) ^ (a >> 32) ^ (a >> 96));
}
struct alignas(16) Line {
    int m;
    Vect v;
    alignas(16) Y y;
    void init(int rem) {
        each(rem, [&](int j) { v[j] = mix(y[j]); });
    }
};
struct alignas(16) Layer {
    int n = 0;
    Line d[216];
    Line *next(int m) {
        auto *r = &d[n++];
        r->m = m;
        return r;
    }
};
// A plan holds an anchor pair with nine prescribed ordinates. It builds
// the separate one-site extensions, then joins pairs of them. Each
// interpolating cubic is kept once, with its known values at free sites.
struct alignas(16) Plan {
    int n3 = 0, n2 = 0, U0 = 0;
    int triples[84], pairs[36], idT[65536], idP[65536];
    // Ratios L_T(j)/L_T(x), defined for x outside T.
    const Line *ref[84];
    int outer[7];
    int n = 0;
    Layer l0;
    Layer l1[16];
    int count = 0;
    int h;
    U32 epoch = 0;
    int pairCover[36] = {};
    int cov3[84] = {};
    int count3 = 0;
    const Line *use2[16][36];
    alignas(16) Y fresh[36];
    Vect fsig[36];

    const Vect *low[330], *high[330];
    const Y *Lw[330], *Hi[330], *Ok[330];
    int lowN, highN, a;
    int rem[5];
    // Counters allow an empty bucket check without clearing a large table.
    U32 seen[5][2048]{};
    int head[5][2048], prev[5][330];
    uint64_t last[330] = {}, tick = 0;
    int matches[330];

    void make(Edge e, const Table &data, int cnt) {
        U0 = e.a | e.b | e.r;
        n = cnt;
        l0.n = 0;
        int j = 0;
        each(full ^ U0, [&](int q) { outer[j++] = q; });
        n2 = 0;
        n3 = 0;
        subsets(U0, 2, [&](int t) {
            idP[t] = n2;
            pairs[n2++] = t;
        });
        subsets(U0, 3, [&](int t) {
            idT[t] = n3;
            triples[n3++] = t;
        });
        assert(n2 == 36 && n3 == 84);
        for (int i = 0; i < n; i++) {
            auto *d = l0.next(data[i].m);
            d->y = data[i].y;
            d->init(full ^ U0);
            subsets(d->m, 3, [&](int t) { ref[idT[t]] = d; });
        }
    }
    // New four-hit words must use the added site and three old sites.
    // The old triple allows one multiple of its monic locator to be added.
    void single(int x) {
        auto &d = l1[x];
        d.n = 0;
        F v = l0.d[h].y[x];
        count3++;
        for (int i = 0; i < n; i++)
            if (l0.d[i].y[x] == v) {
                subsets(l0.d[i].m, 3, [&](int t) { cov3[idT[t]] = count3; });
                subsets(l0.d[i].m, 2, [&](int t) { use2[x][idP[t]] = &l0.d[i]; });
            }
        for (int t = 0; t < 84; t++)
            if (cov3[t] != count3) {
                int m = triples[t] | bit(x);
                auto *g = d.next(m);
                const auto *cx = ref[t];
                F delta = sub(v, cx->y[x]);
                const Rule &r = rule(m);
                int k = pop(triples[t] & (bit(x) - 1));
                for (int l = 0; l < 7; l++) {
                    int j = outer[l];
                    g->y[j] = add(cx->y[j], mul(delta, r.a[j][k]));
                    g->v[j] = mix(g->y[j]);
                }
                each(triples[t], [&](int j) { use2[x][idP[triples[t] ^ bit(j)]] = g; });
            }
    }
    void insert(const Line &g, int m) {
        int k = pop(m);
        if (k >= 6)
            Ok[a++] = &g.y;
        else if (k == 5) {
            Hi[highN] = &g.y;
            high[highN++] = &g.v;
        } else {
            Lw[lowN] = &g.y;
            low[lowN++] = &g.v;
        }
    }
    void mark(int m) {
        for (int k = m; k; k &= k - 1) {
            int l = bit(fst(k));
            for (int j = k ^ l; j; j &= j - 1)
                pairCover[idP[l | bit(fst(j))]] = count;
        }
    }
    // A remaining new word hits exactly two old points and both additions.
    // A covering pair has already been used by a cubic with more old hits.
    void combine(int x, int y) {
        lowN = highN = a = 0;
        count++;
        int un = full ^ U0 ^ bit(x) ^ bit(y);
        int nt = 0;
        each(un, [&](int j) { rem[nt++] = j; });
        auto &b = l0.d[h];
        F u = b.y[x], v = b.y[y];
        for (int j = 0; j < n; j++) {
            const auto &g = l0.d[j];
            bool l = g.y[x] == u, r = g.y[y] == v;
            int m = g.m | (l ? bit(x) : 0) | (r ? bit(y) : 0);
            insert(g, m);
            if (l && r)
                mark(g.m);
        }
        for (int j = 0; j < l1[x].n; j++) {
            const auto &g = l1[x].d[j];
            if (g.y[y] == v) {
                mark(g.m ^ bit(x));
                Hi[highN] = &g.y;
                high[highN++] = &g.v;
            } else {
                Lw[lowN] = &g.y;
                low[lowN++] = &g.v;
            }
        }
        for (int j = 0; j < l1[y].n; j++) {
            const auto &g = l1[y].d[j];
            if (g.y[x] != u) {
                Lw[lowN] = &g.y;
                low[lowN++] = &g.v;
            }
        }
        for (int t = 0; t < 36; t++)
            if (pairCover[t] != count) {
                int m = pairs[t] | bit(x) | bit(y);
                const auto *ref = use2[x][t];
                const auto &r = rule(m);
                F delta = sub(v, ref->y[y]);
                int k = pop(m & (bit(y) - 1));
                for (int l = 0; l < 5; l++) {
                    int j = rem[l];
                    fresh[t][j] = add(ref->y[j], mul(delta, r.a[j][k]));
                    fsig[t][j] = mix(fresh[t][j]);
                }
                Lw[lowN] = &fresh[t];
                low[lowN++] = &fsig[t];
            }
        assert(a >= 3 && a < 20);
        hist11[a]++;
        total11++;
    }

    // Extend two sites. A four-hit word needs both new symbols, a
    // five-hit word needs one, and words with six hits are always counted.
    template <class Pass> void fill(Pass pass) {
        epoch++;
        int goal = 6 - a;
        assert(goal > 0);
        int best[5] = {}, vv[5][330];
        const Y *points[330];
        for (int i = 0; i < highN; i++)
            points[i] = Hi[i];
        for (int i = 0; i < a; i++)
            points[highN + i] = Ok[i];
        for (int w = 0; w < 5; w++) {
            int j = rem[w];
            for (int i = 0; i < highN + a; i++) {
                int c = 0;
                for (int t = 0; t < highN; t++)
                    if ((*points[i])[j] == (*Hi[t])[j])
                        ++c;
                if (c > best[w])
                    best[w] = c;
                vv[w][i] = c;
            }
        }
        if (highN >= goal)
            for (int r = 0; r < 5; r++)
                for (int s = 0; s < r; s++) {
                    if (best[r] + best[s] < goal)
                        continue;
                    int j = rem[r], k = rem[s];
                    for (int i = 0; i < highN + a; i++) {
                        if (vv[r][i] + best[s] < goal)
                            continue;
                        F x = (*points[i])[j];
                        for (int l = 0; l < highN + a; l++) {
                            if (vv[r][i] + vv[s][l] < goal)
                                continue;
                            F y = (*points[l])[k];
                            int d = 0;
                            for (int t = 0; t < highN; t++)
                                d += int((*Hi[t])[j] == x || (*Hi[t])[k] == y);
                            if (d >= goal)
                                pass(j, k, x, y, 0);
                        }
                    }
                }
        // Consider the last four-hit word using both new positions. Hashes
        // can only create extra candidates. Compare full field values for
        // every winning pair, including all prior words in its buckets.
        for (int i = 0; i < lowN; i++) {
            ++tick;
            int votes[5] = {};
            int b1 = 0, b2 = 0;
            int c = 0;
            int touch[330];
            for (int w = 0; w < 5; w++) {
                int j = rem[w];
                U32 val = (*low[i])[j];
                if (highN) {
                    for (int t = 0; t < highN; t++)
                        votes[w] += int((*high[t])[j] == val);
                    if (votes[w] > b1) {
                        b2 = b1;
                        b1 = votes[w];
                    } else if (votes[w] > b2)
                        b2 = votes[w];
                }
                U32 slot = val % 2048;
                int begin = seen[w][slot] != epoch ? -1 : head[w][slot];
                prev[w][i] = begin;
                seen[w][slot] = epoch;
                head[w][slot] = i;
                for (int k = begin; k >= 0; k = prev[w][k])
                    if ((*low[k])[j] == val) {
                        if (last[k] != tick) {
                            last[k] = tick;
                            matches[k] = 0;
                            touch[c++] = k;
                        }
                        matches[k] |= bit(w);
                    }
            }
            if (min(highN, b1 + b2) + c + 1 < goal)
                continue;
            int hits[5][5] = {}, mx = 0;
            for (int q = 0; q < c; q++) {
                int bits = matches[touch[q]];
                if ((bits & (bits - 1)) == 0)
                    continue;
                each(bits, [&](int j) {
                    each(bits & (bit(j) - 1), [&](int k) { mx = max(mx, ++hits[j][k]); });
                });
            }
            if (min(highN, b1 + b2) + mx + 1 < goal)
                continue;
            for (int r = 0; r < 5; r++)
                for (int s = 0; s < r; s++) {
                    if (min(highN, votes[r] + votes[s]) + hits[r][s] + 1 < goal)
                        continue;
                    int j = rem[r], k = rem[s];
                    F x = (*Lw[i])[j], y = (*Lw[i])[k];
                    int d = 1;
                    for (int t = 0; t < highN; t++)
                        d += int((*Hi[t])[j] == x || (*Hi[t])[k] == y);
                    for (int q = 0; q < c; q++) {
                        int t = touch[q];
                        d += int((*Lw[t])[j] == x && (*Lw[t])[k] == y);
                    }
                    if (d >= goal)
                        pass(j, k, x, y, 1);
                }
        }
    }
};

int rankedTriple[65536] = {};
void orderTriples() {
    for (int A = 0; A <= full; A++)
        if (pop(A) == 3) {
            int best = 65536;
            for (int a = 1; a < 16; a += 2)
                for (int b = 0; b < 16; b++) {
                    int B = perm(A, a, b);
                    if (B < best) {
                        best = B;
                    }
                }
            rankedTriple[A] = best;
        }
}
// A triple covering eleven sites can start at any of its edges. When
// the other four marks are uniquely known, the smallest orbit suffices.
bool reduced(Edge e, int m) {
    for (int w : {e.a, e.b}) {
        int u = (e.r | w) & m;
        if (pop(u) == 3 && rankedTriple[u] < e.r)
            return false;
    }
    return true;
}

struct Dec {
    int d = 0;
    const Rule *r = nullptr;
};
struct Profile {
    int d;
    alignas(16) Y z;
    vector<Dec> q4, q5, big;
    Profile(int D, const Y &in) : d(D), z(in) {
        // Every four-set interpolates one cubic. Store a word at
        // the lexicographically first four of its hits, and only there.
        for (int a = D; a; a &= a - 1) {
            int i = a & -a;
            for (int b = a ^ i; b; b &= b - 1) {
                int j = b & -b;
                for (int c = b ^ j; c; c &= c - 1) {
                    int k = c & -c;
                    for (int e = c ^ k; e; e &= e - 1) {
                        int l = e & -e;
                        int m = i | j | k | l;
                        const auto &r = rules[ri[m]];
                        int sup = m;
                        for (int u = D ^ m; u; u &= u - 1) {
                            int v = fst(u);
                            if (r.eval(z, v) == z[v]) {
                                sup |= bit(v);
                                if (bit(v) < l)
                                    break;
                            }
                        }
                        if (first4(sup) != m)
                            continue;
                        auto &dest = pop(sup) == 4 ? q4 : (pop(sup) == 5 ? q5 : big);
                        dest.push_back({sup, &r});
                    }
                }
            }
        }
    }
    // Every remaining four-hit term must match both free sites.
    // Every remaining five-hit term must match at least one.
    int bestTwo(int i, int j, F &u, F &v) const {
        map<pair<F, F>, int> both;
        map<F, int> left, right;
        int a = int(big.size()), ret = a, lbest = 0, rbest = 0;
        u = v = 0;
        for (auto t : q5) {
            F x = t.r->eval(z, i), y = t.r->eval(z, j);
            lbest = max(lbest, ++left[x]);
            rbest = max(rbest, ++right[y]);
            both[{x, y}]--;
        }
        for (auto t : q4)
            both[{t.r->eval(z, i), t.r->eval(z, j)}]++;
        for (auto [x, xc] : left)
            for (auto [y, yc] : right) {
                auto it = both.find({x, y});
                int sc = xc + yc + a + (it == both.end() ? 0 : it->second);
                if (sc > ret) {
                    ret = sc;
                    u = x;
                    v = y;
                }
            }
        for (auto [t, k] : both) {
            auto xi = left.find(t.first), yi = right.find(t.second);
            int sc =
                a + k + (xi == left.end() ? 0 : xi->second) + (yi == right.end() ? 0 : yi->second);
            if (sc > ret) {
                ret = sc;
                u = t.first;
                v = t.second;
            }
        }
        if (a + lbest > ret) {
            ret = a + lbest;
            for (auto [x, k] : left)
                if (k == lbest)
                    u = x;
        }
        if (a + rbest > ret) {
            ret = a + rbest;
            for (auto [y, k] : right)
                if (k == rbest)
                    v = y;
        }
        return ret;
    }
};
void printFull(const Y &z, int size) {
    auto p = Profile(full, z);
    assert(int(p.big.size()) >= size);
    cout << "WITNESS " << size << " actual " << p.big.size() << " values";
    for (auto a : z)
        cout << " " << U(a >> 64) << ":" << U(a);
    cout << endl;
    for (auto q : p.big)
        cout << q.d << " ";
    cout << endl;
}
struct Output {
    int best = 0;
    long long actual = 0, hard = 0;
    set<array<F, 8>> Seen13, Seen14;
    int outer[7];
    void start(int d) {
        Seen13.clear();
        Seen14.clear();
        int k = 0;
        each(full ^ d, [&](int j) { outer[k++] = j; });
        assert(k == 7);
    }
    bool unique(int use, const Y &z, int s) {
        alignas(16) array<F, 8> key{};
        key[0] = use;
        for (int i = 0; i < 7; i++)
            if (use & bit(outer[i]))
                key[i + 1] = z[outer[i]];
        return (s == 13 ? Seen13 : Seen14).insert(key).second;
    }
    void exact14(int use, const Y &z, bool verified = false) {
        assert(pop(use) == 14);
        if (!verified && !unique(use, z, 14))
            return;
        actual++;
        Profile prof(use, z);
        int a = prof.big.size();
        assert(a >= 9);
        int rest = full ^ use;
        int i = fst(rest), j = fst(rest ^ bit(i));
        int single = 0;
        for (int t : {i, j}) {
            F choices[256];
            int b = 0;
            for (const auto &r : prof.q5) {
                F v = r.r->eval(z, t);
                int k = 1;
                for (int h = 0; h < b; h++)
                    k += choices[h] == v;
                choices[b++] = v;
                single = max(single, k);
            }
        }
        if (a + single < 14)
            return;
        hard++;
        F u = 0, v = 0;
        int value = prof.bestTwo(i, j, u, v);
        if (value > best) {
            best = value;
            if (value > 21) {
                Y t = z;
                t[i] = u;
                t[j] = v;
                printFull(t, best);
            }
        }
    }
};
Output finish;

// The two new coordinates bring at least six cubics to six hits.
// For a fourteenth site to raise this to nine, every required new word
// must have exactly five old hits. Such a word had 3, 4 or 5 of the 11.
long long tested13 = 0, passed13 = 0, reached14 = 0, many13 = 0;
int mx11 = 0, mx13 = 0;
struct Fives {
    int n = 0;
    const Y *ptr[330];
    alignas(16) Y pool[165];
    void reset() { n = 0; }
    template <class Pass>
    void search(const Y &base, int marked, int x, int y, F tx, F ty, Plan &t, Pass pass) {
        tested13++;
        alignas(16) Y z = base;
        z[x] = tx;
        z[y] = ty;
        int use = marked | bit(x) | bit(y);
        int cnt = t.a;
        int ext = full ^ use;
        n = 0;
        for (int i = 0; i < t.highN; i++) {
            const auto *l = t.Hi[i];
            if ((*l)[x] == tx || (*l)[y] == ty)
                cnt++;
            else
                ptr[n++] = l;
        }
        for (int i = 0; i < t.lowN; i++) {
            const auto *l = t.Lw[i];
            bool a = (*l)[x] == tx, b = (*l)[y] == ty;
            cnt += int(a && b);
            if (a != b)
                ptr[n++] = l;
        }
        assert(cnt >= 6);
        mx13 = max(mx13, cnt);
        passes[13][cnt]++;
        if (cnt >= 9) {
            many13++;
            pass(use, z, cnt);
            return;
        }
        // The old three sites and x determine a unique possible additional hit through y.
        int np = 0;
        each(marked, [&](int i) {
            int below = marked & (bit(i) - 1);
            each(below, [&](int j) {
                int left = below & (bit(j) - 1);
                each(left, [&](int k) {
                    int m = bit(i) | bit(j) | bit(k) | bit(x);
                    const Rule &r = rules[ri[m]];
                    if (r.eval(z, y) != ty)
                        return;
                    for (int v = marked ^ (m ^ bit(x)); v; v &= v - 1) {
                        int u = fst(v);
                        if (r.eval(z, u) == z[u])
                            return;
                    }
                    auto &l = pool[np++];
                    each(ext, [&](int u) { l[u] = r.eval(z, u); });
                    ptr[n++] = &l;
                });
            });
        });
        assert(n <= 330);
        if (n + cnt < 9)
            return;
        each(ext, [&](int j) {
            for (int i = 0; i < n; i++) {
                F value = (*ptr[i])[j];
                int add = 1;
                for (int h = 0; h < i; h++)
                    add += int((*ptr[h])[j] == value);
                if (cnt + add != 9)
                    continue;
                alignas(16) Y out = z;
                out[j] = value;
                passed13++;
                pass(use | bit(j), out, 9);
            }
        });
    }
};
Fives fives;

int maxA[17] = {};
long long active12 = 0, seeds13 = 0, trial15 = 0, goal12 = 0;
set<array<F, 8>> raw12, raw13;
bool uniqueY(int active, const Y &z, set<array<F, 8>> &cache) {
    alignas(16) array<F, 8> key{};
    key[0] = active;
    for (int i = 0; i < 7; i++)
        if (active & bit(finish.outer[i]))
            key[i + 1] = z[finish.outer[i]];
    return cache.insert(key).second;
}
void check15(int D, const Y &z) {
    assert(pop(D) == 15);
    trial15++;
    int j = fst(full ^ D);
    Profile pr(D, z);
    int a = int(pr.big.size());
    assert(a >= 14);
    maxA[15] = max(maxA[15], a);
    map<F, int> hits;
    F opt = 0;
    int peak = a;
    for (auto q : pr.q5) {
        F v = q.r->eval(z, j);
        int count = ++hits[v];
        if (a + count > peak) {
            peak = a + count;
            opt = v;
        }
    }
    if (peak > finish.best) {
        finish.best = peak;
        if (peak > 21) {
            Y y = z;
            y[j] = opt;
            printFull(y, peak);
        }
    }
}
// For a pair of new sites, each old five-hit word covers either an
// entire row or column of the two-dimensional table. An old four-hit
// word covers exactly one cell. Recheck row-column overlaps explicitly.
struct Duo {
    vector<array<F, 2>> five;

    vector<pair<F, int>> proj[2];
    map<array<F, 2>, int> extra;
    int a;
    Duo(const Profile &pr, int i, int j) {
        a = int(pr.big.size());
        map<F, int> m[2];
        for (auto q : pr.q5) {
            F x = q.r->eval(pr.z, i), y = q.r->eval(pr.z, j);
            m[0][x]++;
            m[1][y]++;
            five.push_back({x, y});
        }
        for (int k = 0; k < 2; k++)
            for (auto h : m[k])
                proj[k].push_back(h);
        for (auto q : pr.q4) {
            F x = q.r->eval(pr.z, i), y = q.r->eval(pr.z, j);
            extra[{x, y}]++;
        }
    }
    template <class Visit> void table(int target, Visit visit) const {
        int need = target - a;
        if (int(five.size()) >= need) {
            for (auto [x, r] : proj[0])
                for (auto [y, s] : proj[1]) {
                    if (r + s < need)
                        continue;
                    int d = 0;
                    for (auto t : five)
                        d += int(t[0] == x || t[1] == y);
                    if (d >= need)
                        visit(x, y);
                }
        }
        for (auto [xy, c] : extra) {
            if (c + int(five.size()) < need)
                continue;
            int d = c;
            for (auto t : five)
                d += int(t[0] == xy[0] || t[1] == xy[1]);
            if (d >= need)
                visit(xy[0], xy[1]);
        }
    }
};
// Any pair of extensions reaching fourteen words on fifteen sites is relevant.
void rich13(int D, const Y &z) {
    assert(pop(D) == 13);
    if (!finish.unique(D, z, 13))
        return;
    Profile pr(D, z);
    int a = int(pr.big.size());
    maxA[13] = max(maxA[13], a);
    seeds13++;
    assert(a >= 9);
    assert(a < 14);
    int ext = full ^ D;
    each(ext, [&](int j) {
        map<F, int> f;
        for (auto q : pr.q5) {
            F v = q.r->eval(z, j);
            if (++f[v] + a == 14) {
                Y y = z;
                y[j] = v;
                finish.exact14(D | bit(j), y);
            }
        }
        each(ext & (bit(j) - 1), [&](int k) {
            Duo pair(pr, j, k);
            pair.table(14, [&](F x, F y) {
                alignas(16) Y b = z;
                b[j] = x;
                b[k] = y;
                check15(D | bit(j) | bit(k), b);
            });
        });
    });
}
void ordinary13(int D, const Y &z) {
    assert(pop(D) == 13);
    if (!uniqueY(D, z, raw13))
        return;
    Profile pr(D, z);
    int a = int(pr.big.size());
    if (a < 6)
        return;
    if (a >= 9) {
        rich13(D, z);
        return;
    }
    each(full ^ D, [&](int j) {
        map<F, int> f;
        for (auto q : pr.q5) {
            F v = q.r->eval(z, j);
            if (++f[v] + a == 9) {
                Y y = z;
                y[j] = v;
                finish.exact14(D | bit(j), y);
            }
        }
    });
}
// On a 12-site projection a new word with two additional marks is
// already determined by four old ones. The 9-word case is handled separately.
void ordinary12(int D, const Y &z) {
    assert(pop(D) == 12);
    if (!uniqueY(D, z, raw12))
        return;
    Profile pr(D, z);
    int a = int(pr.big.size());
    if (a < 6)
        return;
    maxA[12] = max(maxA[12], a);
    active12++;
    if (a >= 9) {
        // At most four new cubics can use all three of the next sites.
        // At least one needed for fourteen therefore has four old hits.
        goal12++;
        assert(a <= 9);
        each(full ^ D, [&](int j) {
            auto use = [&](const vector<Dec> &rows) {
                for (auto q : rows) {
                    alignas(16) Y y = z;
                    y[j] = q.r->eval(z, j);
                    rich13(D | bit(j), y);
                }
            };
            use(pr.q4);
            use(pr.q5);
        });
        return;
    }
    int ext = full ^ D;
    each(ext, [&](int j) {
        map<F, int> f;
        for (auto q : pr.q5) {
            F v = q.r->eval(z, j);
            if (++f[v] + a == 9) {
                Y y = z;
                y[j] = v;
                rich13(D | bit(j), y);
            }
        }
        each(ext & (bit(j) - 1), [&](int k) {
            Duo pair(pr, j, k);
            pair.table(9, [&](F x, F y) {
                alignas(16) Y b = z;
                b[j] = x;
                b[k] = y;
                finish.exact14(D | bit(j) | bit(k), b);
            });
        });
    });
}
void clearEdge(int mask) {
    raw12.clear();
    raw13.clear();
    finish.start(mask);
}
void report() {
    cout << "active12 " << active12 << " goal12 " << goal12 << " rich13 " << seeds13 << " 15 "
         << trial15 << endl;
    cout << "max11 " << mx11 << " max12 " << maxA[12] << " max13 " << mx13 << " maxRich13 "
         << maxA[13] << " max15 " << maxA[15] << endl;
    cout << "14 " << finish.actual << " hard " << finish.hard << " peak " << finish.best << endl;
}

// Spot checks use a second, direct enumeration of all four-subsets.
// On five free sites the five values identify a cubic uniquely.
using Projection = array<F, 5>;
long long crosschecks = 0;
void directCheck(const Plan &plan, int D, const Y &z) {
    Profile pr(D, z);
    assert(int(pr.big.size()) == plan.a);
    assert(int(pr.q5.size()) == plan.highN);
    assert(int(pr.q4.size()) == plan.lowN);
    auto compare = [&](const vector<Dec> &rows, const Y *const *ptr) {
        set<Projection> exact, incremental;
        for (size_t i = 0; i < rows.size(); i++) {
            alignas(16) Projection a{}, b{};
            for (int j = 0; j < 5; j++) {
                int x = plan.rem[j];
                a[j] = rows[i].r->eval(z, x);
                b[j] = (*ptr[i])[x];
            }
            exact.insert(a);
            incremental.insert(b);
        }
        assert(exact.size() == rows.size() && exact == incremental);
    };
    compare(pr.big, plan.Ok);
    compare(pr.q5, plan.Hi);
    compare(pr.q4, plan.Lw);
    ++crosschecks;
}
void fieldCheck() {
    // Test the multiplication routine against repeated doubling.
    U seed = 0x243f6a8885a308d3ULL;
    auto step = [&]() {
        seed = 6364136223846793005ULL * seed + 1442695040888963407ULL;
        return seed;
    };
    auto value = [&]() {
        F t = step();
        t = (t << 64) | step();
        return t >= p ? t - p : t;
    };
    for (int i = 0; i < 4096; i++) {
        F a = i < 8 ? p - 1 - i : value(), b = i < 8 ? p - 1 - i * 2 : value();
        F prod = 0, x = a;
        for (F y = b; y; y >>= 1) {
            if (y & 1)
                prod = add(prod, x);
            x = add(x, x);
        }
        assert(prod == mul(a, b));
    }
}

long long freeMerged = 0, freeActive = 0, events = 0;
void affineCase(int sites, const Y &base, const Y &slope, const int *masks) {
    // Two selected polynomials that agree identically in the parameter
    // prevent every specialization from giving six distinct words.
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < i; j++) {
            auto &r = rule(masks[i]);
            bool same = true;
            each(masks[j], [&](int t) {
                if (r.eval(base, t) != base[t] || r.eval(slope, t) != slope[t])
                    same = false;
            });
            if (same) {
                freeMerged++;
                return;
            }
        }
    assert(pop(sites) == 13);
    freeActive++;
    set<F> bad;
    auto record = [&](F a, F b) {
        if (a)
            bad.insert(mul(b, power(a, p - 2)));
    };
    subsets(sites, 5, [&](int m) {
        const Rule &r = rule(m);
        int j = fst(m ^ first4(m));
        record(sub(r.eval(slope, j), slope[j]), sub(base[j], r.eval(base, j)));
    });
    // Generic agreement sets follow from interpolation over the rational
    // function field with indeterminate parameter. A maximum of eight
    // generic six-hit words forces a new agreement in any 14-site extension.
    int a = 0;
    vector<int> rich;
    subsets(sites, 4, [&](int m) {
        const auto &r = rule(m);
        int hit = m;
        each(sites ^ m, [&](int j) {
            if (r.eval(base, j) == base[j] && r.eval(slope, j) == slope[j])
                hit |= bit(j);
        });
        if (first4(hit) != m)
            return;
        if (pop(hit) >= 6)
            ++a;
        else if (pop(hit) == 5)
            rich.push_back(m);
    });
    assert(a >= 6 && a < 9);
    // If the new site is to create the required words, their predicted
    // values must coincide there. Include every special pairwise crossing.
    each(full ^ sites, [&](int j) {
        map<pair<F, F>, int> count;
        for (int m : rich) {
            auto &r = rule(m);
            F u = r.eval(slope, j), v = r.eval(base, j);
            for (auto [q, k] : count)
                record(sub(q.first, u), sub(v, q.second));
            int total = ++count[{u, v}];
            assert(total + a < 9);
        }
    });
    events += bad.size();
    for (F z : bad) {
        alignas(16) Y w = base;
        each(sites, [&](int j) { w[j] = add(w[j], mul(z, slope[j])); });
        ordinary13(sites, w);
    }
}

using Six = array<int, 6>;
constexpr Six examples[] = {{63, 455, 504, 3591, 3640, 4032},   {1985, 6594, 7748, 63, 2695, 5383},
                            {4032, 4547, 5701, 63, 6790, 3335}, {1985, 6594, 3654, 63, 6789, 5383},
                            {1985, 2502, 5702, 63, 6787, 7429}, {924, 7196, 8064, 63, 963, 7235},
                            {63, 455, 504, 3672, 5800, 7104},   {63, 455, 504, 3784, 5968, 7072},
                            {63, 455, 504, 3672, 5856, 7048},   {3784, 5744, 7056, 63, 455, 4584},
                            {3672, 5800, 7008, 63, 455, 4568},  {3784, 5688, 6992, 63, 455, 4584},
                            {4032, 5720, 6824, 63, 455, 4592},  {3784, 5744, 6936, 63, 455, 4584},
                            {3672, 5800, 6960, 63, 455, 4568},  {3672, 5800, 6960, 63, 455, 7616},
                            {3672, 5800, 7056, 63, 455, 7520},  {3936, 5432, 6744, 963, 3269, 63},
                            {952, 7224, 8064, 63, 963, 7237},   {3480, 5800, 6960, 63, 963, 7237},
                            {63, 455, 4592, 3595, 7728, 4032},  {963, 3269, 4000, 63, 5464, 6712},
                            {63, 455, 4568, 3595, 3696, 6048},  {63, 3595, 5688, 455, 4032, 4592}};
// In the exceptional case a common fresh site has unknown symbol Z.
// Every other new value is affine in Z. Each required comparison has
// the form u Z = v. Cross multiplication suffices until the final test.
struct Equation {
    // u z = v. Identity is the independent zero condition.
    F u = 0, v = 0;
    bool impose(F a, F b) {
        if (!a)
            return !b;
        if (!u) {
            u = a;
            v = b;
            return true;
        }
        return mul(a, v) == mul(u, b);
    }
};
struct Function {
    F a = 0, b = 0;
    F eval(F z) const { return add(mul(a, z), b); }
};
struct Extra {
    int mask = 0, seen = 0;
    alignas(16) Y values{};
};
struct Tail {
    int pick, common, old[3], use[3], outer[4], places, base, available;

    alignas(16) Extra e[3];
    alignas(16) Y word;
    alignas(16) Function f[3][16];
    int incoming[4] = {};
    int tie[16] = {};
    int oldRows[3];
    long long placements = 0, maps = 0, checks = 0, solutions = 0, valid = 0, flex = 0;
    // Check that all marked words are distinct by comparing the actual four-set interpolants.
    bool distinct(const Y &z, int outside, int *news) {
        int masks[6] = {oldRows[0], oldRows[1], oldRows[2], news[0], news[1], news[2]};
        for (int i = 0; i < 6; i++) {
            auto &r = rule(masks[i]);
            int hit = 0;
            each(base | outside, [&](int j) {
                if (r.eval(z, j) == z[j])
                    hit |= bit(j);
            });
            assert((hit & masks[i]) == masks[i]);
            for (int j = 0; j < i; j++)
                if ((masks[j] & hit) == masks[j])
                    return false;
        }
        return true;
    }
    void complete(const Equation &eq, int outside) {
        checks++;
        int news[3] = {old[0], old[1], old[2]};
        for (int j = 0; j < places; j++)
            for (int i = 0; i < 3; i++)
                if (use[i] & outer[j])
                    news[i] |= bit(incoming[j]);
        if (!eq.u) {
            ++flex;
            alignas(16) Y baseVal = word, slope{};
            baseVal[incoming[0]] = 0;
            slope[incoming[0]] = 1;
            for (int j = 1; j < places; j++) {
                int k = incoming[j];
                for (int i = 0; i < 3; i++)
                    if (use[i] & outer[j]) {
                        baseVal[k] = f[i][k].b;
                        slope[k] = f[i][k].a;
                        break;
                    }
            }
            int marks[6] = {oldRows[0], oldRows[1], oldRows[2], news[0], news[1], news[2]};
            affineCase(base | outside, baseVal, slope, marks);
            return;
        }
        ++solutions;
        F z = mul(eq.v, power(eq.u, p - 2));
        alignas(16) Y y = word;
        y[incoming[0]] = z;
        for (int j = 1; j < places; j++) {
            int k = incoming[j];
            for (int i = 0; i < 3; i++)
                if (use[i] & outer[j]) {
                    y[k] = f[i][k].eval(z);
                    break;
                }
        }
        if (!distinct(y, outside, news))
            return;
        valid++;
        if (pop(base | outside) == 13)
            ordinary13(base | outside, y);
        else {
            assert(pop(base | outside) == 12);
            ordinary12(base | outside, y);
        }
    }
    void put(int depth, int left, Equation eq) {
        if (depth == places) {
            complete(eq, available ^ left);
            return;
        }
        assert(0 < depth && depth < 4);
        int pos = outer[depth];
        for (int w = left; w; w &= w - 1) {
            int j = fst(w);
            bool ok = true;
            int first = -1;
            Equation next = eq;
            for (int i = 0; i < 3; i++)
                if (use[i] & pos) {
                    if (first < 0)
                        first = i;
                    else if (!next.impose(sub(f[first][j].a, f[i][j].a),
                                          sub(f[i][j].b, f[first][j].b))) {
                        ok = false;
                        break;
                    }
                }
            if (ok) {
                incoming[depth] = j;
                put(depth + 1, left ^ bit(j), next);
            }
        }
    }
    void assigned() {
        maps++;
        int constant[3], nconst = 0;
        for (int i = 0; i < 3; i++) {
            int t = old[i];
            int s = pop(t);
            assert(s + pop(use[i]) == 6 && s >= 3);
            auto &data = e[i];
            data.mask = t;
            if (s == 3)
                t |= bit(fst(base ^ t));
            auto &r = rule(t);
            if (s == 6) {
                for (int k = t; k; k &= k - 1) {
                    int j = fst(k);
                    if (r.eval(word, j) != word[j])
                        return;
                }
            } else {
                if (s == 4)
                    constant[nconst++] = i;
                each(available, [&](int j) { data.values[j] = r.eval(word, j); });
            }
        }
        placements++;
        for (int w = available; w; w &= w - 1) {
            int j = fst(w);
            Equation eq;
            for (int l = 0; l < nconst; l++) {
                int i = constant[l];
                assert(use[i] & outer[0]);
                if (!eq.impose(1, e[i].values[j]))
                    goto impossible;
            }
            for (int i = 0; i < 3; i++)
                if (use[i]) {
                    auto &q = e[i];
                    assert(use[i] & outer[0]);
                    if (pop(q.mask) == 4) {
                        each(available ^ bit(j), [&](int h) { f[i][h] = {0, q.values[h]}; });
                    } else {
                        auto &r = rule(q.mask | bit(j));
                        int k = pop(q.mask & (bit(j) - 1));
                        each(available ^ bit(j), [&](int h) {
                            F a = r.a[h][k];
                            f[i][h] = {a, sub(q.values[h], mul(q.values[j], a))};
                        });
                    }
                }
            incoming[0] = j;
            put(1, available ^ bit(j), eq);
        impossible:;
        }
    }
    void mapLast(int pos, int left) {
        if (!left) {
            assigned();
            return;
        }
        const Six &s = examples[pick];
        int x = 1 << fst(left);
        int targets = tie[fst(x)];
        for (int a = targets; a; a &= a - 1) {
            int i = a & -a;
            if (pos & i)
                continue;
            for (int t = 0; t < 3; t++)
                if (s[t + 3] & x)
                    old[t] |= i;
            mapLast(pos | i, left ^ x);
            for (int t = 0; t < 3; t++)
                if (s[t + 3] & x)
                    old[t] ^= i;
        }
    }
    void visit(int a, int b, int c, const Y &y, int high) {
        auto &s = examples[pick];
        int pattern = s[0] | s[1] | s[2];
        base = a | b | c;
        available = full ^ base;
        if (pop(pattern) != pop(base))
            return;
        oldRows[0] = a;
        oldRows[1] = b;
        oldRows[2] = c;
        int beyond = (s[3] | s[4] | s[5]) & ~pattern;
        int have = 3;
        common = beyond;
        for (int i = 0; i < 3; i++) {
            use[i] = s[i + 3] & beyond;
            if (!use[i])
                have++;
            else
                common &= use[i];
            old[i] = 0;
        }
        if (high < have)
            return;
        for (int d = 1; d < 8; d++) {
            int pre = pattern, img = base;
            for (int j = 0; j < 3; j++) {
                pre &= d & bit(j) ? s[j] : ~s[j];
                img &= d & bit(j) ? oldRows[j] : ~oldRows[j];
            }
            if (pop(pre) != pop(img))
                return;
            each(pre, [&](int t) { tie[t] = img; });
        }
        assert(common);
        word = y;
        outer[0] = common & -common;
        places = 1;
        each(beyond ^ outer[0], [&](int j) {
            assert(places < 4);
            outer[places++] = bit(j);
        });
        mapLast(0, pattern);
    }
};
Tail rows[24];
// The companion Python program checks the coverage of the patterns.
// For each possible initial triple, place the rest by equal membership
// classes. Solving the linear equations covers the remaining ordinates.
void runTails() {
    init();
    auto all = edge_orbits();
    assert(all.size() == 75724);
    Table d;
    static_assert(std::size(examples) == 24);
    for (int i = 0; i < 24; i++)
        rows[i].pick = i;
    long long steps = 0, splits = 0, mark10 = 0, actual4 = 0;
    for (auto e : all) {
        int n = table(e, d);
        int u = e.r | e.a | e.b;
        if (!any_of(d.begin(), d.begin() + n - 2, [](auto &x) { return pop(x.m) >= 5; }))
            continue;
        clearEdge(u);
        alignas(16) Y w{};
        each(e.b, [&](int j) { w[j] = L[e.r][j]; });
        for (int h = 0; h < n - 2; h++)
            if (pop(d[h].m) >= 5) {
                int a = e.r | e.a, b = e.r | e.b;
                auto check = [&](int mask, int hi) {
                    for (auto &t : rows) {
                        t.visit(a, b, mask, w, hi);
                        t.visit(b, a, mask, w, hi);
                    }
                };
                if (pop(d[h].m) == 6) {
                    splits++;
                    check(d[h].m, 3);
                }
                each(full ^ u, [&](int j) {
                    w[j] = d[h].y[j];
                    int high = 2;
                    for (int k = 0; k < n - 2; k++)
                        high += int(pop(d[k].m) + (d[k].y[j] == w[j]) >= 6);
                    assert(high <= 4);
                    actual4 += high == 4;
                    subsets(d[h].m, 5, [&](int m) {
                        mark10++;
                        check(m | bit(j), high);
                    });
                    w[j] = 0;
                });
            }
        if (++steps % 2000 == 0)
            cout << "progress " << steps << " " << tm() << endl;
    }
    assert(splits == 4 && mark10 == 168091 && actual4 == 648);
    assert(freeActive + freeMerged == 96 && events == 38064);
    cout << "complete " << steps << " splits " << splits << " marked10 " << mark10 << " cases4 "
         << actual4 << endl;
    for (auto &t : rows)
        cout << "row " << t.pick << " maps " << t.maps << " entered " << t.placements << " solved "
             << t.solutions << " free " << t.flex << " valid " << t.valid << endl;
    cout << "free merged " << freeMerged << " free active " << freeActive << " events " << events
         << endl;
    report();
}
Plan work;
// Process every normalized triple covering eleven sites, then try
// the twelfth and thirteenth sites needed for six complete words.
void scan(int pieces, int part) {
    init();
    orderTriples();
    auto all = edge_orbits();
    assert(all.size() == 75724);
    int t = 0, shard = 0;
    Table d;
    for (auto e : all) {
        if (shard++ % pieces != part)
            continue;
        int n = table(e, d);
        work.make(e, d, n);
        clearEdge(work.U0);
        for (int h = 0; h < n - 2; h++) {
            if (pop(d[h].m) == 4 && !reduced(e, d[h].m))
                continue;
            work.h = h;
            for (int x : work.outer)
                work.single(x);
            for (int i = 0; i < 7; i++)
                for (int j = 0; j < i; j++) {
                    int x = work.outer[i], y = work.outer[j];
                    work.combine(x, y);
                    int dom = work.U0 | bit(x) | bit(y);
                    alignas(16) Y center = {};
                    each(e.b, [&](int j) { center[j] = L[e.r][j]; });
                    center[x] = d[h].y[x];
                    center[y] = d[h].y[y];
                    mx11 = max(mx11, work.a);
                    assert(work.a < 6);
                    if (total11 % 4096 == 1)
                        directCheck(work, dom, center);
                    if (work.a + work.highN >= 6)
                        for (int r : work.rem) {
                            for (int t = 0; t < work.highN; t++) {
                                F v = (*work.Hi[t])[r];
                                int f = 1;
                                for (int l = 0; l < t; l++)
                                    f += int((*work.Hi[l])[r] == v);
                                if (f + work.a == 6) {
                                    alignas(16) Y w = center;
                                    w[r] = v;
                                    ordinary12(dom | bit(r), w);
                                }
                            }
                        }
                    work.fill([&](int r, int s, F a, F b, int type) {
                        flag11++;
                        stage[type]++;
                        alignas(16) Y form = center;
                        form[r] = a;
                        form[s] = b;
                        if (!uniqueY(dom | bit(r) | bit(s), form, raw13))
                            return;
                        fives.search(center, dom, r, s, a, b, work, [&](int mask, const Y &z, int) {
                            reached14++;
                            if (pop(mask) == 14)
                                finish.exact14(mask, z);
                            else
                                rich13(mask, z);
                        });
                    });
                }
        }
        if (++t % 1000 == 0)
            cout << "step " << t << " time " << tm() << " total " << total11 << " flags " << flag11
                 << endl;
    }
    report();
    cout << "total " << t << " 11-sites " << total11 << " flags " << flag11 << " sec " << tm()
         << endl;
    cout << "uses 5-only " << stage[0] << " uses 4 " << stage[1] << endl;
    cout << "mx11 " << mx11 << " mx13 " << mx13 << " many " << many13 << " pass13 " << passed13
         << " next " << reached14 << endl;
    cout << "actual " << finish.actual << " hard " << finish.hard << " peak " << finish.best
         << endl;
    for (int j = 6; j <= mx13; j++)
        cout << "13 " << j << " " << passes[13][j] << endl;
    for (int j = 0; j < 20; j++)
        if (hist11[j])
            cout << "a " << j << " " << hist11[j] << endl;
    cout << "new 13-site centres " << tested13 << endl;
    cout << "direct projection checks " << crosschecks << endl;
    assert(t == (int(all.size()) + pieces - 1 - part) / pieces);
}

bool parseNonnegative(std::string_view s, int &value) {
    const char *end = s.data() + s.size();
    auto result = std::from_chars(s.data(), end, value);
    return result.ec == std::errc{} && result.ptr == end && value >= 0;
}
} // namespace

int main(int argc, char **argv) {
    int parts = 1, part = 0;
    bool templates = argc == 2 && std::string_view(argv[1]) == "--templates";
    if (!templates && argc != 1) {
        if (argc != 4 || std::string_view(argv[1]) != "--part" || !parseNonnegative(argv[2], parts) ||
            !parseNonnegative(argv[3], part) || parts < 1 || parts > 75724 || part >= parts) {
            std::cerr << "usage: six_exact [--templates | --part PARTS INDEX]\n";
            return 2;
        }
    }
    fieldCheck();
    if (templates)
        runTails();
    else
        scan(parts, part);
    if (finish.best > 21) {
        std::cerr << "A longer list was found.\n";
        return 1;
    }
    if (templates)
        std::cout << "All 24 exceptional patterns passed.\n";
    else
        std::cout << "Passed part " << part << " of " << parts << " of the eleven-site scan.\n";
    return 0;
}
