// Proximity Prize. Exclude eleven bad scalars at n=16, k=8, e=4 for
// 10 <= floor(q/2^128) <= 14. See docs/research/proximity-gap/mca-eleven.md.
// c++ -O3 -std=c++17 probe_mca_eleven.cpp -o /tmp/eleven && /tmp/eleven
#ifdef NDEBUG
#error "The certificate requires assertions."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>

#include <map>
#include <vector>
using namespace std;
namespace {
// Canonical coefficients modulo z^8+1. Sets of sites are 16-bit masks.
using A = array<int64_t, 8>;
using Vec = array<A, 4>;
A operator*(const A &a, const A &b) {
    A r{};
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            r[(i + j) % 8] += (i + j < 8 ? 1 : -1) * a[i] * b[j];
    return r;
}
A operator-(A a, const A &b) {
    for (int i = 0; i < 8; i++)
        a[i] -= b[i];
    return a;
}
A operator+(A a, const A &b) {
    for (int i = 0; i < 8; i++)
        a[i] += b[i];
    return a;
}
int nx(int &s) {
    assert(s);
    int i = __builtin_ctz(s);
    s &= s - 1;
    return i;
}
int pop(int v) { return __builtin_popcount(v); }
int mov(int s, int a, int b) {
    int r = 0;
    while (s)
        r |= 1 << ((a * nx(s) + b) % 16);
    return r;
}
A root(int i) {
    A r{};
    r[i % 8] = i < 8 ? 1 : -1;
    return r;
}
Vec loc(int s) {
    Vec a{};
    a[0][0] = 1;
    while (s) {
        A x = root(nx(s));
        for (int i = 3; i >= 0; i--)
            a[i] = (i ? a[i - 1] : A{}) - a[i] * x;
    }
    return a;
}
A dot(const Vec &a, const Vec &b) {
    A r{};
    for (int i = 0; i < 4; i++)
        r = r + a[i] * b[i];
    return r;
}
Vec orth(const Vec &a, const Vec &b, const Vec &c) {
    Vec r;
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) % 4, k = (i + 2) % 4, l = (i + 3) % 4;
        auto t = a[j] * (b[k] * c[l] - b[l] * c[k]) + a[k] * (b[l] * c[j] - b[j] * c[l]) +
                 a[l] * (b[j] * c[k] - b[k] * c[j]);
        r[i] = i % 2 ? A{} - t : t;
    }
    return r;
}
template <size_t N> array<int64_t, N / 2> down(array<int64_t, N> f) {
    array<int64_t, N / 2> g{};
    for (int i = 0; i < int(N); i++)
        for (int j = i; j < int(N); j += 2) {
            int k = (i + j) / 2;
            int64_t a = (i == j ? 1 : 2) * f[i] * f[j];
            if ((k >= int(N) / 2) != (i % 2 != 0))
                a = -a;
            g[k % (N / 2)] += a;
        }
    return g;
}
// Odd part after two relative norms. Zero means no restriction.
int normpart(A f) {
    auto v = down(down(f));
    int64_t s = v[0], t = v[1];
    assert(!s || !t || s == t || s == -t);
    if (!s)
        s = t;
    if (s < 0)
        s = -s;
    if (!s)
        return 0;
    while (!(s & 1))
        s >>= 1;
    assert(s <= (1 << 24));
    return s;
}
using Bits = __uint128_t;
// low + high*2^128 = a power of p. A further multiplication is only
// needed while high < 10. The low 128 bits are handled in two limbs.
bool admissible(uint64_t p) {
    Bits low = 1;
    uint64_t high = 0;
    do {
        Bits x = Bits(uint64_t(low)) * p;
        Bits y = (low >> 64) * p + (x >> 64);
        high = high * p + uint64_t(y >> 64);
        low = (y << 64) | uint64_t(x);
    } while (high < 10);
    return high < 15 && (low & 15) == 1;
}
constexpr int limit = 1 << 19;
bool composite[limit];
int good[limit];
void prepare() {
    for (int p = 3; p < limit; p += 2)
        if (!composite[p]) {
            bool keep = admissible(p);
            for (int j = p; j < limit; j += 2 * p) {
                if (j > p)
                    composite[j] = true;
                if (keep)
                    good[j] = good[j] ? -1 : p;
            }
        }
}
Vec f[65536];
vector<int> masks;
int pairs = 0, hi = 0, ntests = 0;
using List = vector<int>;
int indexof[65536], orderID[560][560], baseID;
int indexpair(int a, int b) { return orderID[indexof[a]][indexof[b]]; }
long long selections = 0, centers = 0;

int rows[8], colors[8], cent[4];
A val(int m, int i) {
    A t{1};
    while (m)
        t = t * (root(i) - root(nx(m)));
    return t;
}
using L = uint64_t;
// Compare V_U(i)/V_U(j) with V_V(i)/V_V(j), cancelling common factors.
L ratio_norm(int U, int V, int i, int j) {
    int a = U & ~V, b = V & ~U;
    if (a == b)
        return 0;
    A d = val(a, i) * val(b, j) - val(b, i) * val(a, j);
    auto v = down(down(d));
    int64_t s = v[0], t = v[1];
    assert(!s || !t || s == t || s == -t);
    if (!s)
        s = t;
    if (s < 0)
        s = -s;
    if (!s)
        return 0;
    while (!(s & 1))
        s >>= 1;
    return s;
}
int target, G, P;
long long results[9];
using W = __int128_t;
// Larger determinants need 128-bit intermediates at the second step.
W oddnorm(A f) {
    int64_t l = 0;
    for (auto x : f)
        l += abs(x);
    assert(l < (int64_t(1) << 31));
    auto g = down(f);
    W s = W(g[0]) * g[0] - W(g[2]) * g[2] + 2 * W(g[1]) * g[3];
    W t = 2 * W(g[0]) * g[2] - W(g[1]) * g[1] + W(g[3]) * g[3];
    assert(!s || !t || s == t || s == -t);
    if (!s)
        s = t;
    if (s < 0)
        s = -s;
    if (s)
        while (!(s & 1))
            s >>= 1;
    return s;
}
W widegcd(W a, W b) {
    while (b) {
        W r = a % b;
        a = b;
        b = r;
    }
    return a;
}
A invprod(int T, int u) {
    A r{1};
    while (T) {
        int x = nx(T), d = (x + 16 - u) % 16;
        A h{};
        for (int i = 0; i < 8; i++) {
            h = h + root((i * d + 16 - u) % 16);
            if (((i + 1) * d) % 16 == 8)
                break;
        }
        assert((root(u) - root(x)) * h == A{2});
        r = r * h;
    }
    return r;
}
// Five-site syndrome lines. Any three of the six outside hits through a
// common site have reciprocal cubic evaluation vectors of rank at most 2.
bool representative(int s) {
    for (int a = 1; a < 16; a += 2)
        for (int b = 0; b < 16; b++)
            if (mov(s, a, b) < s)
                return false;
    return true;
}
using Column = array<A, 5>;
void five_sites() {
    long long tested = 0, quintics = 0;
    int orbits = 0;
    for (int U = 0; U < 65536; U++)
        if (pop(U) == 5 && representative(U)) {
            orbits++;
            int u[5], m = U;
            for (int &x : u)
                x = nx(m);
            int outside = 65535 ^ U;
            List four;
            for (int s = outside; s; s = (s - 1) & outside) {
                if (pop(s) == 4)
                    four.push_back(s);
                if (pop(s) != 5)
                    continue;
                // V_U/V_s would have to be constant on four of the last six sites.
                int last = outside ^ s;
                for (int K = last; K; K = (K - 1) & last)
                    if (pop(K) == 4) {
                        int t = K, x = nx(t);
                        L h = 0;
                        while (t)
                            h = gcd(h, ratio_norm(U, s, x, nx(t)));
                        assert(h && h < limit && !good[h]);
                        quintics++;
                    }
            }
            assert(four.size() == 330);
            map<int, Column> inv;
            for (int common = outside; common;) {
                int b = 1 << nx(common);
                List ks;
                for (int K : four)
                    if (K & b) {
                        int t = K ^ b;
                        if (!inv.count(t))
                            for (int i = 0; i < 5; i++)
                                inv[t][i] = invprod(t, u[i]);
                        ks.push_back(t);
                    }
                vector<const Column *> pts;
                for (int t : ks)
                    pts.push_back(&inv.at(t));
                for (int i = 0; i < (int)ks.size(); i++)
                    for (int j = 0; j < i; j++)
                        for (int k = 0; k < j; k++) {
                            if (pop(ks[i] | ks[j] | ks[k]) < 8)
                                continue;
                            W h = 0;
                            const auto &a = *pts[i], &bcol = *pts[j], &c = *pts[k];
                            for (int r = 0; r < 5 && h != 1; r++)
                                for (int s = 0; s < r && h != 1; s++)
                                    for (int t = 0; t < s && h != 1; t++) {
                                        auto D = a[r] * (bcol[s] * c[t] - bcol[t] * c[s]) -
                                                 a[s] * (bcol[r] * c[t] - bcol[t] * c[r]) +
                                                 a[t] * (bcol[r] * c[s] - bcol[s] * c[r]);
                                        h = widegcd(h, oddnorm(D));
                                    }
                            assert(h && h < limit && !good[h]);
                            tested++;
                        }
            }
        }
    printf("five-site orbits %d, quintic configurations %lld, common-site triples %lld\n", orbits,
           quintics, tested);
    assert(orbits == 47 && quintics == 325710 && tested == 20990200);
    fflush(stdout);
}

// Three hits inside the same six sites. The pairs of U are indexed
// by G, its complement, and P. Check the rank of five outside hits.
// For each pair use any unaffected site and divide by the value there
// at a fixed reference hit missing that pair. Both choices of the
// touched site are tested for the fifth hit.
bool rankok(int Z, int skip, L mod) {
    int S[5] = {rows[0], rows[1], rows[2], rows[3], Z};
    for (int sw = 0; sw < 2; sw++) {
        A Y[5][3];
        int j = 0;
        for (int group : {G, 15 ^ G, 0}) {
            int m = group ? 0 : P;
            for (int i = 0; i < 4; i++)
                if ((group >> i) & 1)
                    m |= 1 << cent[i];
            int a = nx(m), b = nx(m);
            int ref = 0;
            while (ref < 4 && ((group >> colors[ref]) & 1))
                ref++;
            assert(ref < 4);
            for (int t = 0; t < 5; t++) {
                int u = t < 4 ? (cent[colors[t]] == a ? b : a) : (group == skip && sw ? b : a);
                Y[t][j] = val(S[ref], u) * invprod(S[t], u);
            }
            j++;
        }
        W h = mod;
        bool ok = true;
        for (int i = 0; i < 5 && ok; i++)
            for (int j = 0; j < i && ok; j++)
                for (int k = 0; k < j && ok; k++) {
                    A d{};
                    for (int t = 0; t < 3; t++) {
                        int u = (t + 1) % 3, v = (t + 2) % 3;
                        d = d + Y[i][t] * (Y[j][u] * Y[k][v] - Y[j][v] * Y[k][u]);
                    }
                    h = widegcd(h, oddnorm(d));
                    if (h && h < limit && !good[h])
                        ok = false;
                }
        if (ok)
            return true;
    }
    return false;
}
// Assign the single shared center site (color) to each triple.
// Edges give necessary ratio conditions, even without solving for labels.
void assign(int k, int groups[4], int edges[16], L mod) {
    if (k == target) {
        if (target == 4) {
            int h = 0, t = 0;
            for (int j = 0; j < 4; j++) {
                if ((G >> colors[j]) & 1)
                    h++;
                else
                    t++;
            }
            if (!h || !t)
                return;
            // fifth triple may meet any pair in U.
            int M = 65535 ^ P;
            for (int i : cent)
                M ^= 1 << i;
            bool extend = false;
            for (int Z = M; Z; Z = (Z - 1) & M)
                if (pop(Z) == 3) {
                    bool ok = true;
                    for (int j = 0; j < 4; j++)
                        if (pop(Z & rows[j]) > 1)
                            ok = false;
                    if (!ok)
                        continue;
                    for (int skip : {G, 15 ^ G, 0}) {
                        L n = mod;
                        auto check = [&](int X, int x, int y) {
                            for (int j = 0; j < 4; j++)
                                if (!((X >> colors[j]) & 1)) {
                                    n = gcd(n, ratio_norm(rows[j], Z, x, y));
                                    break;
                                }
                        };
                        if (skip != 0) {
                            int s = P, i = nx(s);
                            check(0, i, nx(s));
                        }
                        for (int g : {G, 15 ^ G})
                            if (skip != g) {
                                int s = g, i = nx(s);
                                check(g, cent[i], cent[nx(s)]);
                            }
                        if ((n == 0 || n >= limit || good[n]) && rankok(Z, skip, n)) {
                            extend = true;
                            break;
                        }
                    }
                    if (extend)
                        break;
                }
            if (!extend)
                return;
        }

        results[target]++;
        return;
    }
    for (int c = 0; c < 4; c++)
        if (groups[c] < 3) {
            colors[k] = c;
            bool ok = true;
            int fresh = 0;
            L next = mod;
            // If two triples sharing a site have the same color, they make
            // another six-site union. Other colored triples meet it at most once.
            for (int i = 0; i < k; i++)
                for (int j = i + 1; j <= k; j++)
                    if (colors[i] == colors[j] && (rows[i] & rows[j])) {
                        if (j < k) {
                            if (pop((rows[i] | rows[j]) & rows[k]) + (colors[i] == c) > 1)
                                ok = false;
                        } else
                            for (int v = 0; v < k; v++)
                                if (v != i &&
                                    pop((rows[i] | rows[j]) & rows[v]) + (colors[v] == c) > 1)
                                    ok = false;
                    }
            if (!ok)
                continue;
            // Negative indices represent the one or two projected pair hits.
            // edges[h] stores the first five-site union forcing the ratio on h.
            for (int v = (target == 8 ? 0 : target == 4 ? -2 : -1); v < k && ok; v++)
                if (v < 0 || (rows[k] & rows[v])) {
                    int rem =
                            15 ^ ((1 << c) | (v == -2 ? 15 ^ G : (v == -1 ? G : 1 << colors[v]))),
                        W = rows[k] | (v < 0 ? P : rows[v]);
                    for (int h = rem; h; h = (h - 1) & rem)
                        if (pop(h) == 2) {
                            if (!edges[h]) {
                                edges[h] = W;
                                fresh |= 1 << h;
                            } else {
                                int m = h, i = nx(m), j = nx(m);
                                L r = ratio_norm(W, edges[h], cent[i], cent[j]);
                                next = gcd(next, r);
                                if (next && (next < limit && !good[next])) {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                }
            if (ok) {
                groups[c]++;
                assign(k + 1, groups, edges, next);
                groups[c]--;
            }
            while (fresh)
                edges[nx(fresh)] = 0;
        }
}

void choose(int k, const List &v, int d, int U, L p) {
    if (pop(U) > 12)
        return;
    if (k == target) {
        int used = 0, twice = 0, three = 0, four = 0;
        for (int j = 0; j < target; j++) {
            int x = rows[j];
            if (x & four)
                return;
            four |= x & three;
            three |= x & twice;
            twice |= x & used;
            used |= x;
        }
        selections++;
        int M = 65535 ^ U;
        for (int I = M; I; I = (I - 1) & M)
            if (pop(I) == 4) {
                centers++;
                int t = I;
                for (int &x : cent)
                    x = nx(t);
                if (target == 8) {
                    int groups[4] = {}, edges[16] = {};
                    assign(0, groups, edges, p);
                    continue;
                }
                for (G = 1; G < 15; G++)
                    if (target == 4 ? (pop(G) == 2 && G < 8) : pop(G) == 8 - target) {
                        int groups[4] = {}, edges[16] = {};
                        for (int i = 0; i < 4; i++)
                            groups[i] = target == 4 ? 1 : ((G >> i) & 1);
                        assign(0, groups, edges, p);
                    }
            }
        return;
    }
    for (int i = d; i + target - k <= int(v.size()); i++) {
        bool ok = true;
        for (int j = 0; j < k; j++)
            if (pop(rows[j] & v[i]) > 1 || (target == 8 && indexpair(rows[j], v[i]) < baseID)) {
                ok = false;
                break;
            }
        if (ok) {
            rows[k] = v[i];
            choose(k + 1, v, i + 1, U | v[i], p);
        }
    }
}
// A projected pair fixes the ratio of the cubic values at its sites.
void projected_pair() {
    for (int d : {1, 2, 4, 8}) {
        P = 1 | (1 << d);
        vector<int> v;
        for (int i = 0; i < 65536; i++)
            if (pop(i) == 3 && !(i & P))
                v.push_back(i);
        for (int i = 0; i < (int)v.size(); i++) {
            List w;
            map<int, List> extra;
            for (int j = i + 1; j < (int)v.size(); j++) {
                auto t = ratio_norm(v[i], v[j], 0, d);
                assert(t < limit && good[t] >= 0);
                if (!t)
                    w.push_back(v[j]);
                else if (good[t])
                    extra[good[t]].push_back(v[j]);
            }
            rows[0] = v[i];
            for (int n : {7, 6, 4}) {
                target = n;
                choose(1, w, 0, P | v[i], 0);
                for (auto &[p, r] : extra) {
                    List a = w;
                    a.insert(a.end(), r.begin(), r.end());
                    choose(1, a, 0, P | v[i], p);
                }
            }
        }
    }
    printf("pair selections %lld, centers %lld, survivors %lld %lld %lld\n", selections, centers,
           results[7], results[6], results[4]);
    assert(!results[7] && !results[6] && !results[4] && centers > 0);
    fflush(stdout);
}
bool full(const Vec &g, int m) {
    int t = m;
    while (t) {
        auto a = f[m ^ (1 << nx(t))];
        if (dot(g, a) == A{})
            return false;
    }
    return true;
}
void bucket(const Vec &g, int B, int C, int D, List base, const vector<pair<int, int>> &extras) {
    if (!full(g, B) || !full(g, C) || !full(g, D))
        return;
    base.erase(remove_if(base.begin(), base.end(), [&](int E) { return !full(g, E); }),
               base.end());
    baseID = indexpair(B, C);
    if (indexpair(B, D) < baseID || indexpair(C, D) < baseID)
        return;
    rows[0] = B;
    rows[1] = C;
    rows[2] = D;
    if (base.size() >= 5) {
        choose(3, base, 0, B | C | D, 0);
    }
    map<int, List> extra;
    for (auto [p, E] : extras)
        if (full(g, E))
            extra[p].push_back(E);
    for (auto &[p, w] : extra)
        if (w.size() + base.size() >= 5) {
            w.insert(w.end(), base.begin(), base.end());
            choose(3, w, 0, B | C | D, p);
        }
}
void one(int B, int C) {
    vector<int> v, t;
    for (int D : masks)
        if (pop(B & D) <= 1 && pop(C & D) <= 1)
            ((D & 1) ? t : v).push_back(D);
    pairs++;
    for (int D : v) {
        Vec g = orth(f[B], f[C], f[D]);
        List base;
        vector<pair<int, int>> extras;
        for (auto w : {&v, &t})
            for (int E : *w) {
                if (pop(D & E) > 1 || (!(E & 1) && E <= D))
                    continue;
                int s = normpart(dot(g, f[E]));
                assert(s < limit);
                hi = max(hi, s);
                if (!s)
                    base.push_back(E);
                if (good[s]) {
                    assert(good[s] > 0);
                    extras.push_back({good[s], E});
                }
                ntests++;
            }
        if (base.size() + extras.size() >= 5)
            bucket(g, B, C, D, base, extras);
    }
}
// No projected pair. Normalize an intersecting pair of triples with
// minimal orbit index, then choose the least triple missing site 0.
void eight_triples() {
    target = 8;
    selections = 0;
    centers = 0;
    for (int i = 0; i < 65536; i++)
        if (pop(i) <= 3) {
            if (pop(i) == 3)
                masks.push_back(i);
            f[i] = loc(i);
        }
    for (int i = 0; i < int(masks.size()); i++)
        indexof[masks[i]] = i;
    for (int i = 0; i < int(masks.size()); i++)
        for (int j = 0; j < int(masks.size()); j++) {
            int B = masks[i], C = masks[j], r = B & C;
            int val = 0x7fffffff;
            if (pop(r) == 1) {
                int x = nx(r);
                for (int a = 1; a < 16; a += 2) {
                    int b = mov(B, a, (16 - x) * a), c = mov(C, a, (16 - x) * a);
                    val = min(val, indexof[min(b, c)] * 560 + indexof[max(b, c)]);
                }
            }
            orderID[i][j] = val;
        }
    for (int B : masks)
        if (B & 1)
            for (int C : masks)
                if (C > B && (B & C) == 1) {
                    bool ok = true;
                    for (int a = 3; a < 16; a += 2) {
                        int b = mov(B, a, 0), c = mov(C, a, 0);
                        if (minmax(b, c) < minmax(B, C))
                            ok = false;
                    }
                    if (ok)
                        one(B, C);
                }
    printf("pairs %d, comparisons %d, maximum odd part %d\n", pairs, ntests, hi);
    printf("triple selections %lld, centers %lld, survivors %lld\n", selections, centers,
           results[8]);
    assert(pairs == 559 && ntests == 59965048 && hi == 106879);
    assert(selections == 632599 && centers == 1034137 && !results[8]);
}
} // namespace
int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) {
        std::fprintf(stderr, "usage: probe_mca_eleven (no arguments)\n");
        return 2;
    }
    prepare();
    five_sites();
    projected_pair();
    eight_triples();
}
