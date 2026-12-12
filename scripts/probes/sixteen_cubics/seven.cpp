// Common neighbors at seven agreements on the sixteenth roots for cubics.
#include "field128.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef NDEBUG
#error The census requires assertions
#endif
namespace {
using namespace std;
// Sites are indexed by exponents. A polynomial is stored by its values.
using Poly = array<F, 16>;
int sz(int x) { return __builtin_popcount((unsigned)x); }
bool rep(int m) {
    for (int a = 1; a < 16; a += 2)
        for (int b = 0; b < 16; b++) {
            int t = 0;
            for (int j = 0; j < 16; j++)
                if (m >> j & 1)
                    t |= 1 << ((a * j + b) % 16);
            if (t < m)
                return false;
        }
    return true;
}

struct Rule {
    int mask;
    array<int, 4> idx;
    array<array<F, 4>, 16> w;
    F predict(const Poly &y, int j) const {
        return add(add(mul(w[j][0], y[idx[0]]), mul(w[j][1], y[idx[1]])),
                   add(mul(w[j][2], y[idx[2]]), mul(w[j][3], y[idx[3]])));
    }
};
vector<Rule> rules;
using Row = array<int, 5>;
// Every compatible assignment must be checked even if two assignments
// happen to give the same partial center.
struct Candidates {
    int r = 0;
    int mid[128], c[128];
    Row labels[128];
    Row base;
    Candidates() { base.fill(-1); }
    // Search for an edge in at least three triangles. Non-scalar multiples
    // are processed in decreasing order of the number of required hits.
    template <class Check>
    void triangles(vector<int> (&subs)[32][6], int *hists, int *seenratio, Check check) const {
        constexpr int demand = 3;
        auto dfs = [&](auto &&self, Row word, int open, int next, int depth) -> void {
            if (depth == demand) {
                check(word, open, 0);
                return;
            }
            if (depth >= 1 && open == 0) {
                int success = 0;
                for (int j = next; j < r; ++j) {
                    int hs = 0;
                    for (int t = 0; t < 5; ++t)
                        hs += word[t] == labels[j][t];
                    success += hs >= c[j];
                }
                if (success + depth >= demand)
                    check(word, 0, 0);
                return;
            }
            for (int j = next; j + demand - depth <= r; ++j) {
                int need = c[j];
                for (int t = 0; t < 5; ++t)
                    need -= word[t] == labels[j][t];
                if (need <= 0) {
                    self(self, word, open, j + 1, depth + 1);
                    continue;
                }
                if (need > sz(open))
                    continue;
                for (int m : subs[open][need]) {
                    Row w = word;
                    for (int u = m; u; u &= u - 1)
                        w[__builtin_ctz(unsigned(u))] = labels[j][__builtin_ctz(unsigned(u))];
                    self(self, w, open ^ m, j + 1, depth + 1);
                }
            }
        };
        dfs(dfs, base, 31, 0, 0);
        // A word meeting both anchors on their whole core needs four
        // equal ratios. A cost-3 candidate cannot meet such a word twice
        // off the core. At most one cost-1 candidate is available.
        int low = r, ones = 0;
        while (low && c[low - 1] < 3)
            --low;
        for (int i = low; i < r; ++i)
            ones += c[i] == 1;
        assert(ones <= 1);
        if (r - low < demand - 1)
            return;
        vector<int> used;
        for (int i = low; i < r; ++i)
            for (int j = 0; j < 5; ++j)
                if (c[i] == 2) {
                    int b = labels[i][j];
                    if (!seenratio[b])
                        used.push_back(b);
                    seenratio[b] |= 1 << j;
                }
        for (int b : used) {
            for (int skip = 0; skip < 5; ++skip) {
                Row w;
                w.fill(b);
                w[skip] = -1;
                int success = 0;
                for (int j = low; j < r; ++j) {
                    int need = c[j];
                    for (int t = 0; t < 5; ++t)
                        need -= w[t] == labels[j][t];
                    success += need <= 0;
                    if (need == 1)
                        ++hists[labels[j][skip]];
                }
                if (success >= demand - 1)
                    check(w, 1 << skip, 1);
                for (int j = low; j < r; ++j) {
                    int k = labels[j][skip];
                    if (success < demand - 1 && hists[k] && success + hists[k] >= demand - 1) {
                        w[skip] = k;
                        check(w, 0, 1);
                    }
                    hists[k] = 0;
                }
            }
            seenratio[b] = 0;
        }
    }
};
// Evaluate the exact maximum over fillings, including over larger fields.
struct Offer {
    array<F, 3> value;
    int need;
};
int best_extension(const vector<Offer> &choices, int free) {
    int guaranteed = 0;
    vector<Offer> pending;
    for (auto &c : choices) {
        if (c.need == 0)
            ++guaranteed;
        else if (c.need <= free)
            pending.push_back(c);
    }
    if (!free || pending.empty())
        return guaranteed;
    map<F, int> options;
    for (auto &c : pending)
        ++options[c.value[free - 1]];
    int best = 0;
    for (auto [q, count] : options) {
        if (free == 1)
            best = max(best, count);
        else {
            auto rest = pending;
            for (auto &c : rest)
                c.need -= c.value[free - 1] == q;
            best = max(best, best_extension(rest, free - 1));
        }
    }
    // A value outside the pending predictions cannot add an agreement.
    return guaranteed + best;
}
int maximum(const Poly &y, int missing) {
    int free = sz(missing);
    assert(free <= 3);
    int fixed = 65535 ^ missing;
    vector<Offer> offers;
    int sure = 0;
    for (const Rule &rule : rules) {
        if (rule.mask & missing)
            continue;
        int before = (1 << rule.idx[3]) - 1;
        int earlier = before & fixed & ~rule.mask;
        int later = fixed & ~before & ~rule.mask;
        // Count each cubic only for its first four pinned agreements.
        if (sz(later) + 4 + free < 7)
            continue;
        int known = 4;
        // Require a net gain of at least 3-free extra agreements.
        for (int u = later; u && known < 7; u &= u - 1) {
            if (known + sz(u) + free < 7)
                break;
            int j = __builtin_ctz(unsigned(u));
            known += rule.predict(y, j) == y[j];
        }
        if (known + free < 7)
            continue;
        bool count = true;
        for (int u = earlier; u; u &= u - 1) {
            int j = __builtin_ctz(unsigned(u));
            if (rule.predict(y, j) == y[j]) {
                count = false;
                break;
            }
        }
        if (!count)
            continue;
        if (known >= 7) {
            ++sure;
            continue;
        }
        Offer offer{};
        offer.need = 7 - known;
        int n = 0;
        for (int u = missing; u; u &= u - 1) {
            int j = __builtin_ctz(unsigned(u));
            offer.value[n++] = rule.predict(y, j);
        }
        offers.push_back(offer);
    }
    return sure + best_extension(offers, free);
}

// If an endpoint has another neighbor meeting the opposite endpoint twice,
// the neighbor has three roots after subtracting the first endpoint. Split
// by the number of these roots shared with the core of the anchor pair.
struct Outside {
    struct Fixed {
        array<F, 5> predictions;
        int need;
    };
    vector<Fixed> fixed;
    vector<array<F, 5>> two;
    void init(int core, int side, int opp, const array<int, 5> &js, const vector<int> &masks,
              const vector<Poly> &ratio) {
        for (int h = 0; h < (int)masks.size(); ++h) {
            int triple = masks[h];
            if (triple & ~(core | side) || triple == core)
                continue;
            int common = sz(triple & core);
            auto &R = ratio[h];
            if (common == 2) {
                array<F, 5> row;
                for (int t = 0; t < 5; ++t)
                    row[t] = R[js[t]];
                two.push_back(row);
                continue;
            }
            for (int j = 0; j < 16; ++j)
                if (opp >> j & 1) {
                    int matches = 0;
                    bool earliest = true;
                    for (int k = 0; k < 16; ++k)
                        if ((opp >> k & 1) && R[k] == R[j]) {
                            ++matches;
                            if (k < j)
                                earliest = false;
                        }
                    if (!earliest || matches + common != 2)
                        continue;
                    Fixed w{};
                    w.need = 2 + common;
                    for (int t = 0; t < 5; ++t)
                        w.predictions[t] = mul(R[j], ratio[h + 560][js[t]]);
                    fixed.push_back(w);
                }
        }
    }
    bool accepts(const array<F, 5> &y, int open) const {
        int unknown = sz(open);
        for (auto &w : fixed) {
            int hits = 0;
            for (int t = 0; t < 5; ++t)
                hits += w.predictions[t] == y[t];
            if (hits + unknown >= w.need)
                return true;
        }
        // For common=2 the scalar must agree at four of the five free sites.
        for (auto &R : two) {
            array<F, 5> v;
            for (int t = 0; t < 5; ++t)
                v[t] = mul(y[t], R[t]);
            for (int j = 0; j < 5; ++j)
                if (!(open >> j & 1)) {
                    int hits = 1;
                    for (int k = j + 1; k < 5; ++k)
                        hits += v[k] == v[j];
                    if (hits + unknown >= 4)
                        return true;
                }
        }
        return false;
    }
};
// Once the book-size-three case is excluded, the graph proof supplies
// a diamond with empty fourfold intersection and two hits on its nonedge.
template <class Check>
void search_diamonds(const Candidates &cand, int core, int a, int fixed, const array<int, 5> &js,
                     const vector<int> &masks, const vector<Poly> &scales, const vector<Poly> &pool,
                     const vector<int> &x0, const vector<int> &x1, const vector<F> &coeff,
                     vector<int> (&subs)[32][6], long long *diamonds, Check check) {
    const auto &[r, mid, c, labels, base] = cand;
    Outside extra[2];
    bool init = false;
    // C and D must have exactly two common sites, no shared core sites.
    for (int i = 0; i < r; ++i)
        for (int j = i + 1; j < r; ++j) {
            if (c[i] + c[j] > 5)
                continue;
            int u = mid[i], v = mid[j];
            bool same = false;
            for (int t = core; t; t &= t - 1) {
                int k = __builtin_ctz(unsigned(t));
                if (!pool[u][k] && !pool[v][k])
                    same = true;
            }
            if (same)
                continue;
            int shared = sz(x0[u] & x0[v]) + sz(x1[u] & x1[v]);
            if (shared > 2)
                continue;
            int tie = 0;
            for (int k = 0; k < 5; ++k)
                if (labels[i][k] == labels[j][k])
                    tie |= 1 << k;
            if (shared + sz(tie) < 2)
                continue;
            for (int m : subs[31][c[i]])
                for (int n : subs[31][c[j]]) {
                    if ((m & n) & ~tie || sz(m & n) + shared != 2)
                        continue;
                    int open = 31 ^ (m | n);
                    assert(sz(open) <= 3);
                    ++diamonds[sz(open)];
                    Row y = base;
                    for (int k = 0; k < 5; ++k)
                        if ((m | n) >> k & 1)
                            y[k] = (m >> k & 1) ? labels[i][k] : labels[j][k];
                    if (!init) {
                        extra[0].init(core, a, fixed ^ a, js, masks, scales);
                        extra[1].init(core, fixed ^ a, a, js, masks, scales);
                        init = true;
                    }
                    array<F, 5> left{}, right{};
                    for (int k = 0; k < 5; ++k)
                        if (y[k] >= 0) {
                            left[k] = coeff[y[k]];
                            right[k] = sub(1, left[k]);
                        }
                    if (!extra[0].accepts(left, open) || !extra[1].accepts(right, open))
                        continue;
                    check(y, open, 2);
                }
        }
}

void init_interpolation(const F *x) {

    F inv[16][16] = {};
    for (int a = 0; a < 16; a++)
        for (int b = 0; b < 16; b++)
            if (a != b)
                inv[a][b] = power(sub(x[a], x[b]), p - 2);
    for (int m = 0; m < 65536; m++)
        if (sz(m) == 4) {
            Rule ir{};
            ir.mask = m;
            int z = 0;
            for (int i = 0; i < 16; i++)
                if (m >> i & 1)
                    ir.idx[z++] = i;
            for (int j = 0; j < 16; j++)
                for (int a = 0; a < 4; a++) {
                    F v = 1;
                    for (int b = 0; b < 4; b++)
                        if (a != b)
                            v = mul(v, mul(sub(x[j], x[ir.idx[b]]), inv[ir.idx[a]][ir.idx[b]]));
                    ir.w[j][a] = v;
                }
            rules.push_back(ir);
        }
    assert(rules.size() == 1820);
}

int census() {
    F z = power(5, (p - 1) / 16), x[16];
    assert(power(z, 8) == p - 1);
    for (int j = 0; j < 16; j++)
        x[j] = power(z, j);
    init_interpolation(x);
    vector<int> masks;
    vector<Poly> pol;
    for (int m = 0; m < 65536; m++)
        if (sz(m) == 3) {
            masks.push_back(m);
            Poly v;
            for (int j = 0; j < 16; j++) {
                v[j] = 1;
                for (int i = 0; i < 16; i++)
                    if (m >> i & 1)
                        v[j] = mul(v[j], sub(x[j], x[i]));
            }
            pol.push_back(v);
        }
    vector<int> subs[32][6];
    int hists[12000] = {}, seenratio[12000] = {};
    for (int i = 0; i < 32; ++i)
        for (int m = i; m; m = (m - 1) & i)
            subs[i][sz(m)].push_back(m);
    for (int ai = 0; ai < (int)masks.size(); ai++)
        if (rep(masks[ai])) {
            // Normalize the two endpoints to zero and the monic core locator A.
            auto A = pol[ai];
            vector<Poly> pool;
            set<Poly> seen;
            for (int bi = 0; bi < (int)masks.size(); bi++)
                if (bi != ai) {
                    auto B = pol[bi];
                    int r = sz(masks[ai] & masks[bi]);
                    vector<pair<F, int>> rat;
                    for (int j = 0; j < 16; j++)
                        if (A[j] && B[j])
                            rat.push_back({mul(A[j], power(B[j], p - 2)), j});
                    sort(rat.begin(), rat.end());
                    for (int j = 0, k; j < (int)rat.size(); j = k) {
                        for (k = j + 1; k < (int)rat.size() && rat[j].first == rat[k].first; k++) {
                        }
                        if (k - j + r != 3)
                            continue;
                        Poly v;
                        for (int t = 0; t < 16; t++)
                            v[t] = mul(rat[j].first, B[t]);
                        if (seen.insert(v).second) {
                            pool.push_back(v);
                        }
                    }
                }

            int n = pool.size(), core = masks[ai], rest = 65535 ^ core;
            // Hits outside the core and number of additional hits still required.
            vector<int> x0(n), x1(n), cost(n);

            for (int j = 0; j < 16; ++j) {
                for (int i = 0; i < n; ++i) {
                    if (!pool[i][j])
                        x0[i] |= 1 << j;
                    if (pool[i][j] == A[j])
                        x1[i] |= 1 << j;
                }
            }
            for (int i = 0; i < n; ++i) {
                cost[i] = 1 + sz(core & x0[i]);
                x0[i] &= rest;
                x1[i] &= rest;
            }

            assert(n < 800);
            long long total[3][6] = {}, cnt = 0;
            // Store ratios as small integer identifiers for the two searches.
            vector<vector<int>> ratio(16, vector<int>(n, -1));
            map<F, int> codes;
            for (int j = 0; j < 16; ++j)
                if (rest >> j & 1) {
                    F invA = power(A[j], p - 2);
                    for (int i = 0; i < n; ++i)
                        if (pool[i][j] && pool[i][j] != A[j])
                            ratio[j][i] =
                                codes.try_emplace(mul(pool[i][j], invA), int(codes.size()))
                                    .first->second;
                }
            vector<F> coeff(codes.size());
            assert(codes.size() < 12000);
            for (auto [q, i] : codes)
                coeff[i] = q;
            vector<Poly> scales(1120);
            assert(masks.size() == 560);
            for (int k = 0; k < 560; ++k)
                for (int t = 0; t < 16; ++t)
                    if (A[t] && pol[k][t]) {
                        scales[k][t] = mul(A[t], power(pol[k][t], p - 2));
                        scales[k + 560][t] = power(scales[k][t], p - 2);
                    }
            int best[3] = {};
            long long diamonds[6] = {};
            // Five free sites and two interchangeable blocks of four pinned sites.
            for (int f = rest; f; f = (f - 1) & rest)
                if (sz(f) == 5) {
                    int fixed = rest ^ f;
                    array<int, 5> js;
                    int count = 0;
                    for (int j = 0; j < 16; ++j)
                        if (f >> j & 1)
                            js[count++] = j;
                    vector<int> avail[4];
                    for (int i = 0; i < n; ++i)
                        if (!((x0[i] | x1[i]) & f))
                            avail[cost[i]].push_back(i);
                    for (int a = fixed; a; a = (a - 1) & fixed)
                        if (sz(a) == 4 && a < (fixed ^ a)) {
                            ++cnt;

                            Candidates cand;
                            for (int h = 3; h >= 1; h--)
                                for (int i : avail[h])
                                    if (!(x1[i] & a) && !(x0[i] & (fixed ^ a))) {
                                        int pos = cand.r++;
                                        assert(pos < 128);
                                        cand.c[pos] = h;
                                        cand.mid[pos] = i;
                                        for (int j = 0; j < 5; ++j) {
                                            cand.labels[pos][j] = ratio[js[j]][i];
                                            assert(cand.labels[pos][j] >= 0);
                                        }
                                    }

                            auto check = [&](const Row &word, int open, int col) {
                                ++total[col][sz(open)];
                                Poly y{};
                                for (int j = 0; j < 16; ++j)
                                    if ((fixed ^ a) >> j & 1)
                                        y[j] = A[j];
                                int missing = 0;
                                for (int j = 0; j < 5; ++j)
                                    if (open >> j & 1)
                                        missing |= 1 << js[j];
                                    else
                                        y[js[j]] = mul(A[js[j]], coeff[word[j]]);
                                int value = maximum(y, missing);
                                assert(value >= (col == 2 ? 4 : 5) && value <= 8);
                                best[col] = max(best[col], value);
                            };

                            cand.triangles(subs, hists, seenratio, check);
                            search_diamonds(cand, core, a, fixed, js, masks, scales, pool, x0, x1,
                                            coeff, subs, diamonds, check);
                        }
                }
            assert(cnt == 45045);
            cout << "core " << core << " size " << pool.size() << " | diamonds";
            for (int i = 0; i < 4; i++)
                cout << " " << diamonds[i];
            for (int k = 0; k < 3; k++) {
                cout << " | max " << best[k] << " counts";
                for (int i = 0; i < 4; i++)
                    cout << " " << total[k][i];
            }
            cout << endl;
        }
    return 0;
}
} // namespace
int main() { return census(); }
