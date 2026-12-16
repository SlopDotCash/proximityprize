// Cyclotomic certificate for sixteen-mca-seven.md, section 5.
// Expressions live in Z[z]/(z^8+1). Run with signed overflow checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error enable assertions
#endif
using namespace std;
using L = int64_t;
using W = __int128_t;
using R = array<L, 8>;
const R one = {1};
R mon(int i) {
    i &= 15;
    R a{};
    a[i % 8] = i < 8 ? 1 : -1;
    return a;
}
R operator+(R a, R b) {
    for (int i = 0; i < 8; i++)
        a[i] += b[i];
    return a;
}
R operator-(R a, R b) {
    for (int i = 0; i < 8; i++)
        a[i] -= b[i];
    return a;
}
R operator*(R a, R b) {
    R v{};
    for (int i = 0; i < 8; i++)
        if (a[i])
            for (int j = 0; j < 8; j++)
                v[(i + j) % 8] += ((i + j) < 8 ? 1 : -1) * a[i] * b[j];
    return v;
}
L nmax = 0;
L oddroot(R a) { // Norm, discard factors of two and take square root
    if (a == R{})
        return 0;
    W u[8] = {};
    for (int i = 0; i < 8; i++)
        u[i] = a[i];
    for (int n = 8; n >= 2; n /= 2) {
        W v[8] = {};
        for (int i = 0; i < n; i++)
            for (int j = i % 2; j < n; j += 2)
                v[(i + j) % n / 2] += ((i + j < n) ^ (i % 2) ? 1 : -1) * u[i] * u[j];
        copy(v, v + n, u);
    }
    W t = u[0];
    assert(t > 0);
    while (!(t & 1))
        t >>= 1;
    // Exact integer square root. All roots in this proof are below 2^16.
    assert(t < W(1) << 32);
    L r = 0;
    for (L b = 32768; b; b /= 2)
        if (W(r + b) * (r + b) <= t)
            r += b;
    assert(W(r) * r == t);
    nmax = max(r, nmax);
    return r;
}
int bit(int i) { return 1 << i; }
int pc(int s) { return __builtin_popcount(s); }
int fst(int s) {
    assert(s);
    return __builtin_ctz(s);
}
const int H = 65535;
#define FOR(i, m) for (int _##i = (m), i; _##i && ((i = fst(_##i)), true); _##i &= _##i - 1)
#define SUB(s, m) for (int s = (m); s; s = (s - 1) & (m))
int relabel(int s, int a, int b) {
    int r = 0;
    FOR(i, s) r |= bit((a * i + b) % 16);
    return r;
}
bool rep(int s) {
    for (int a = 1; a < 16; a += 2)
        for (int b = 0; b < 16; b++)
            if (relabel(s, a, b) < s)
                return false;
    return true;
}
R van(int s, int i) {
    R v = one;
    FOR(j, s) v = v * (mon(i) - mon(j));
    return v;
}
R crossdiff(int t, int u, int i, int j) { return van(t, i) * van(u, j) - van(t, j) * van(u, i); }

set<L> cand;
void factor(L x) {
    if (x < 449)
        return;
    for (L i = 3; i * i <= x; i += 2)
        if (x % i == 0) {
            if (i >= 449)
                cand.insert(i);
            while (x % i == 0)
                x /= i;
        }
    if (x >= 449)
        cand.insert(x);
}
void show() {
    cout << "max " << nmax << " candidates ";
    for (L x : cand)
        cout << x << ",";
    cout << endl;
    cand.clear();
    nmax = 0;
}

// Rotate i to zero, apply odd multiplier to j to make it 1,2,4 or 8.
int ids[65536];
int M[4][560][560];
int kind[16][16], perm[16][16][560];
// 0 means equality, 1 rules it out, any larger value is the only possible prime.
int get(int t, int u, int i, int j) {
    return M[kind[i][j]][perm[i][j][ids[t]]][perm[i][j][ids[u]]];
}
void init_ratios() {
    vector<int> ts;
    for (int t = 1; t <= H; t++)
        if (pc(t) == 3) {
            ids[t] = ts.size();
            ts.push_back(t);
        }
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            if (i != j) {
                int a = 1, g = gcd(16, abs(i - j));
                while (((j - i) * a & 15) != g)
                    a += 2;
                kind[i][j] = fst(g);
                for (int t : ts)
                    perm[i][j][ids[t]] = ids[relabel(t, a, (16 - i) * a)];
            }
    for (int j : {1, 2, 4, 8}) {
        for (int t : ts)
            if (!(t & (1 + bit(j))))
                for (int u : ts)
                    if (!(u & (1 + bit(j))) && u <= t) {
                        L v = oddroot(crossdiff(t, u, 0, j));
                        assert(v <= 4513);
                        cand.clear();
                        factor(v);
                        assert(cand.size() <= 1);
                        int r = !v ? 0 : cand.empty() ? 1 : *cand.begin();
                        M[fst(j)][ids[t]][ids[u]] = M[fst(j)][ids[u]][ids[t]] = r;
                        if (t & u)
                            assert(r <= 1);
                    }
    }
}
map<int, int> mixed;
void six(int c) {
    SUB(a, c) if (pc(a) == 3) SUB(b, c ^ a) if (pc(b) == 3 && a < b) {
        int d = c ^ a ^ b;
        // An additional five-match cubic hits two points in each miss triple
        // and one common point, or it hits all of one miss triple.
        int m = 0;
        FOR(i, d)
        FOR(j, b) FOR(x, a) FOR(y, a) if (x < y && get(d, bit(i) | (b ^ bit(j)), x, y) == 0) m++;
        mixed[m]++;
        if (m <= 3)
            continue;
        int v = 0;
        for (int h : {a, b}) {
            bool any = false;
            FOR(x, h) FOR(y, h) if (x < y && get(d, a ^ b ^ h, x, y) != 1) any = true;
            v += any;
        }
        assert(m + v <= 5);
    }
}
int weight[16][16];
map<int, int> weights;
void match4(int c, int r, int sc, int paired) {
    if (!r) {
        weights[sc]++;
        if (sc > 16) {
            assert(paired >= 2 && pc(c & relabel(c, 1, 8)) == 6);
            int odd = pc(c & 0xaaaa);
            assert((sc == 18 && (odd == 3 || odd == 4)) || (sc == 20 && (odd == 0 || odd == 7)));
        }
        return;
    }
    int x = fst(r);
    r ^= bit(x);
    FOR(y, r) match4(c, r ^ bit(y), sc + weight[x][y], paired + (y == x + 8));
}
void seven(int c) {
    int r = H ^ c;
    FOR(i, r) FOR(j, r) if (i < j) {
        int best = 0;
        SUB(t, c) if (pc(t) == 3) {
            int base = 0, k = 0;
            map<int, int> ex;
            SUB(u, c) if (pc(u) == 3) {
                int v = get(t, u, i, j);
                if (!v)
                    base++;
                else if (v > 1)
                    k = max(k, ++ex[v]);
            }
            best = max(best, base + k);
        }
        assert(best <= 5);
        weight[i][j] = best;
    }
    FOR(i, r) match4(c, r ^ bit(i), 0, 0);
}

using Word = array<R, 16>;
R inv[16][16];
struct Rule {
    int t;
    array<R, 4> w;
    R eval(const Word &y) const {
        R a{};
        int h = 0;
        FOR(j, t) { a = a + w[h++] * y[j]; }
        return a;
    }
};
vector<Rule> lag[16];
void init_lagrange() {
    // inv[i][j] is twice the inverse, so a rule predicts eight times a value.
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            if (i != j) {
                R a{};
                for (int h = 0; h < 8 / gcd(16, abs(i - j)); h++)
                    a = a + mon(h * (j - i) - i);
                assert((mon(i) - mon(j)) * a == one + one);
                inv[i][j] = a;
            }
    for (int i = 0; i < 16; i++)
        for (int t = 1; t <= H; t++)
            if (!(bit(i) & t) && pc(t) == 4) {
                Rule rule;
                rule.t = t;
                int h = 0;
                FOR(j, t) {
                    R a = one;
                    FOR(k, t ^ bit(j)) a = a * ((mon(i) - mon(k)) * inv[j][k]);
                    rule.w[h++] = a;
                }
                lag[i].push_back(rule);
            }
}
struct Bucket {
    R val;
    vector<int> fresh, old;
};
vector<Bucket> choices(int c, int i, const Word &y, const vector<int> &hits) {
    vector<Bucket> b;
    for (auto &r : lag[i])
        if ((r.t & c) == r.t) {
            int old = 0;
            for (int t : hits)
                if ((t & r.t) == r.t) {
                    old = t;
                    break;
                }
            // Keep only the lexicographically first four hits of an old cubic.
            if (old && fst(old ^ r.t) < 31 - __builtin_clz(r.t))
                continue;
            R v = r.eval(y);
            int h = 0;
            while (h < (int)b.size() && v != b[h].val)
                h++;
            if (h == (int)b.size())
                b.push_back({v, {}, {}});
            if (old)
                b[h].old.push_back(old);
            else
                b[h].fresh.push_back(r.t | bit(i));
        }
    return b;
}
vector<int> extend(int i, const vector<int> &a, const Bucket &b) {
    vector<int> s = b.fresh;
    for (int t : a)
        s.push_back(find(b.old.begin(), b.old.end(), t) != b.old.end() ? t | bit(i) : t);
    return s;
}
Word addsite(Word y, int i, R v) {
    for (auto &r : y)
        for (L &x : r)
            x *= 8;
    y[i] = v;
    return y;
}
int n7, n8;
map<int, int> hist;
set<L> cand9;
L max9 = 0;
int best9 = 0, checks9 = 0;
using Indices = vector<int>;
int hits8, hits9;
// For each representative, overcount modular collisions separately at
// each candidate prime. Buckets need not collide at the same embedding.
vector<Indices> merges(vector<Bucket> const &b) {
    vector<Indices> v(b.size());
    for (int j = 0; j < (int)b.size(); j++) {
        map<L, Indices> m;
        v[j] = {j};
        for (int l = 0; l < (int)b.size(); l++)
            if (j != l) {
                L x = oddroot(b[j].val - b[l].val);
                assert(x);
                auto saved = cand;
                cand.clear();
                factor(x);
                for (L p : cand) {
                    m[p].push_back(l);
                    saved.insert(p);
                }
                swap(cand, saved);
            }
        for (auto &[p, u] : m) {
            u.push_back(j);
            v.push_back(u);
        }
    }
    return v;
}
void step9(int c, const Word &y, const vector<int> &h) {
    L m = nmax;
    nmax = max9;
    cand9.swap(cand);
    FOR(i, H ^ c) {
        auto b = choices(c, i, y, h);
        for (auto u : merges(b)) {
            int fr = 0, o = 0;
            for (int j : u) {
                fr += b[j].fresh.size();
                o += b[j].old.size();
            }
            for (int t : h)
                o += pc(t) > 5;
            int score = h.size() + fr + (o ? 3 : 0);
            assert(score <= 12);
            best9 = max(score, best9);
            hits9 += u.size() > 1;
            checks9++;
        }
    }
    max9 = nmax;
    nmax = m;
    cand9.swap(cand);
}
void step8(int c, const Word &y, const vector<int> &h) {
    n7++;
    FOR(i, H ^ c) {
        auto b = choices(c, i, y, h);
        for (auto u : merges(b))
            if (u.size() > 1) {
                int fr = 0;
                for (int j : u)
                    fr += b[j].fresh.size();
                hits8++;
                assert(fr < 3);
            }
        for (auto &u : b)
            if (u.fresh.size() >= 3) {
                step9(c | bit(i), addsite(y, i, u.val), extend(i, h, u));
                n8++;
                hist[u.fresh.size() + 3]++;
            }
    }
}
int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) {
        std::cerr << "usage: mca_seven (no arguments)\n";
        return 2;
    }
    // Check the characteristic cutoff. If p^d is in [2^132,18*2^128),
    // then d<=132. For odd primes below 449 this loop never lands there.
    for (int p = 3; p < 449; p += 2) {
        bool prime = true;
        for (int i = 2; i * i <= p; ++i)
            if (p % i == 0)
                prime = false;
        if (!prime)
            continue;
        // q is a three-limb base 2^64 integer, with leading limb < 16
        // before each multiplication.
        using U = __uint128_t;
        uint64_t lo = 1, mid = 0, hi = 0;
        while (hi < 16) {
            U a = U(lo) * p, b = U(mid) * p + (a >> 64);
            lo = uint64_t(a);
            mid = uint64_t(b);
            hi = hi * p + (b >> 64);
        }
        assert(hi >= 18);
    }
    init_ratios();
    for (int c = 1; c <= H; c++)
        if (pc(c) == 7 && rep(c)) {
            six(c ^ H);
            seven(c);
        }
    for (auto [x, n] : mixed)
        cout << "mixed " << x << " " << n << endl;
    for (auto [x, n] : weights)
        cout << "weight " << x << " " << n << endl;
    assert(weights[18] == 4 && weights[20] == 1);
    cand.clear();
    nmax = 0;
    init_lagrange();
    for (int c = 1; c <= H; c++)
        if (pc(c) == 7 && rep(c)) {
            // 3 five-agreement cubics miss three disjoint pairs.
            SUB(a, c)
            if (pc(a) == 2) SUB(b, c ^ a) if (pc(b) == 2 && a < b)
                SUB(d, c ^ a ^ b) if (pc(d) == 2 && b < d) {
                int i = fst(a), j = fst(a ^ bit(i));
                // These triples share a point so reduction creates no new equality.
                if (get(c ^ a ^ b, c ^ a ^ d, i, j) != 0)
                    continue;
                Word y{};
                FOR(x, a) y[x] = van(c ^ a ^ b, x);
                step8(c, y, {c ^ a, c ^ b, c ^ d});
            }
        }
    assert(n7 == 150 && n8 == 99 && checks9 == 32036);
    cout << "7 seeds " << n7 << "; 8 extensions " << n8 << endl;
    for (auto [a, b] : hist)
        cout << a << " " << b << endl;
    cout << "merges " << hits8 << " " << hits9 << endl;
    show();
    cand = cand9;
    nmax = max9;
    cout << "checks " << checks9 << " best " << best9 << " ";
    show();
}
