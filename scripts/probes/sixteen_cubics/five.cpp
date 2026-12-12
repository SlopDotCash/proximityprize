// Maximum list at five agreements on the sixteenth roots for cubics.
// Exact arithmetic in the field of order 2^128-159.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#ifdef NDEBUG
#error The census requires assertions
#endif
namespace {
using namespace std;
using F = __uint128_t;
using U = uint64_t;
constexpr F p = F(0) - 159;
F add(F a, F b) {
    F x = a + b;
    if (x < a)
        return x + 159;
    return x >= p ? x - p : x;
}
F sub(F a, F b) { return a >= b ? a - b : p - (b - a); }
F mul(F a, F b) {
    // Form the product lo + 2^128 hi using four 64-bit limbs.
    F v = F(U(a)) * U(b);
    F t = (a >> 64) * U(b) + (v >> 64);
    F u = F(U(a)) * (b >> 64) + U(t);
    F hi = (a >> 64) * (b >> 64) + (t >> 64) + (u >> 64);
    F lo = (u << 64) | U(v);
    // Fold hi back with 2^128 = 159 (mod p), then fold the carry.
    F w = F(U(hi)) * 159;
    F z = (hi >> 64) * 159 + (w >> 64);
    F h = (z << 64) | U(w);
    F r = lo + h;
    return add(r >= p ? r - p : r, ((z >> 64) + (r < lo)) * 159);
}
F power(F a, F b) {
    F v = 1;
    for (; b; b >>= 1, a = mul(a, a))
        if (b & 1)
            v = mul(v, a);
    return v;
}
F site[16];
using Center = array<F, 16>;
using Masks = vector<int>;
struct Rule {
    int m;
    array<int, 4> i;
    array<F, 4> w;
    F predict(const Center &y) const {
        return add(add(mul(w[0], y[i[0]]), mul(w[1], y[i[1]])),
                   add(mul(w[2], y[i[2]]), mul(w[3], y[i[3]])));
    }
};
vector<Rule> rules[16];
int first(int a) {
    assert(a);
    return __builtin_ctz(unsigned(a));
}
int bit(int i) { return 1 << i; }
int size(int m) { return __builtin_popcount(unsigned(m)); }
constexpr int all = 65535;
const int low[17] = {0, 0, 0, 0, 0, 0, 0, 2, 4, 8, 15, 26, 43, 69, 106, 158, 229};
int high[17] = {};
int reached[17] = {};
set<Masks> seen[17];

void init() {
    F z = power(5, (p - 1) / 16);
    assert(power(z, 8) == p - 1);
    for (int j = 0; j < 16; ++j)
        site[j] = power(z, j);
    F inv[16][16] = {};
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            if (a != b)
                inv[a][b] = power(sub(site[a], site[b]), p - 2);
    for (int x = 0; x < 16; ++x)
        for (int m = 1; m <= all; ++m)
            if (size(m) == 4 && !(m & bit(x))) {
                Rule r{};
                r.m = m;
                int k = 0;
                for (int a = m; a; a &= a - 1) {
                    int i = first(a);
                    r.i[k] = i;
                    F c = 1;
                    for (int b = m ^ bit(i); b; b &= b - 1) {
                        int j = first(b);
                        c = mul(c, mul(sub(site[x], site[j]), inv[i][j]));
                    }
                    r.w[k++] = c;
                }
                rules[x].push_back(r);
            }
}

// The recursion adds a point x only when removing it is a maximal child.
// Every old solution survives. Only quadruples not already covered by an
// old solution can give new ones. Group these by their value at x.
void visit(int d, const Center &y, Masks hits) {
    int m = size(d), l = int(hits.size());
    assert(l >= low[m]);
    high[m] = max(l, high[m]);
    sort(hits.begin(), hits.end());
    hits.push_back(d);
    if (!seen[m].insert(hits).second)
        return;
    hits.pop_back();
    ++reached[m];
    if (m == 16) {
        assert(l == 273);
        int residue = -1;
        for (int t : hits) {
            assert(size(t) == 5);
            int sum = 0;
            for (int b = t; b; b &= b - 1)
                sum += first(b);
            if (residue < 0)
                residue = sum % 16;
            assert(sum % 16 == residue);
        }
        return;
    }
    assert(l < low[m + 1]);
    int need = low[m + 1] - l;
    for (int a = all ^ d; a; a &= a - 1) {
        int x = first(a);
        vector<pair<F, int>> fresh;
        vector<F> old(l);
        for (const auto &r : rules[x])
            if ((r.m & d) == r.m) {
                int i = 0;
                while (i < l && (hits[i] & r.m) != r.m)
                    ++i;
                if (i == l)
                    fresh.emplace_back(r.predict(y), r.m);
                // The first four agreement sites determine the old polynomial.
                else if (first(hits[i] ^ r.m) > 31 - __builtin_clz(unsigned(r.m)))
                    old[i] = r.predict(y);
            }
        sort(fresh.begin(), fresh.end());
        for (int i = 0, j; i < int(fresh.size()); i = j) {
            F v = fresh[i].first;
            for (j = i + 1; j < int(fresh.size()) && fresh[j].first == v; ++j) {
            }
            if (j - i < need || (j - i) * m > 5 * l + 4 * (j - i))
                continue;
            Masks next = hits;
            for (int b = 0; b < l; ++b)
                if (old[b] == v)
                    next[b] |= bit(x);
            for (int b = i; b < j; ++b)
                next.push_back(fresh[b].second | bit(x));
            int count[16] = {};
            for (int t : next)
                if (size(t) == 5)
                    for (int b = t; b; b &= b - 1)
                        ++count[first(b)];
            bool keep = true;
            for (int b = d; b; b &= b - 1)
                if (count[first(b)] < j - i)
                    keep = false;
            if (!keep)
                continue;
            Center yy = y;
            yy[x] = v;
            visit(d | bit(x), yy, next);
        }
    }
}

bool representative(int mask) {
    for (int a = 1; a < 16; a += 2)
        for (int b = 0; b < 16; ++b) {
            int t = 0;
            for (int v = mask; v; v &= v - 1)
                t |= bit((first(v) * a + b) % 16);
            if (t < mask)
                return false;
        }
    return true;
}
void search() {
    int roots = 0;
    for (int d = 1; d <= all; ++d)
        if (size(d) == 7 && representative(d)) {
            ++roots;
            Masks pairs;
            for (int a = d; a; a = (a - 1) & d)
                if (size(a) == 2)
                    pairs.push_back(a);
            for (int a : pairs)
                for (int b : pairs)
                    if (a < b && !(a & b)) {
                        Center y{};
                        int both = d ^ a ^ b;
                        for (int h = a; h; h &= h - 1) {
                            int x = first(h);
                            F v = 1;
                            for (int c = both; c; c &= c - 1)
                                v = mul(v, sub(site[x], site[first(c)]));
                            y[x] = v;
                        }
                        Masks hits;
                        for (int c : pairs) {
                            int t = d ^ c, x = first(t);
                            for (auto &r : rules[x])
                                if (r.m == (t ^ bit(x))) {
                                    if (r.predict(y) == y[x])
                                        hits.push_back(t);
                                    break;
                                }
                        }
                        visit(d, y, hits);
                    }
        }
    assert(roots == 111);
    const int expected[] = {11355, 57478, 16910, 6395, 6153, 4152, 2112, 829, 192, 16};
    const int maxima[] = {3, 7, 12, 22, 33, 54, 83, 127, 189, 273};
    for (int m = 7; m <= 16; ++m) {
        assert(reached[m] == expected[m - 7] && high[m] == maxima[m - 7]);
        if (m < 16)
            assert(low[m] == (low[m + 1] * (m - 4) + m) / (m + 1));
    }
    cout << "seven-site representatives " << roots << endl;
    for (int m = 7; m <= 16; ++m)
        cout << m << " threshold " << low[m] << " count " << reached[m] << " high " << high[m]
             << endl;
}
} // namespace
int main() {
    init();
    search();
}
