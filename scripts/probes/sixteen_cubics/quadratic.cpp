// Bound the two-site neighbors of a five-hit quadratic on a punctured
// order-16 coset. See quadratic-neighbors.md for the connected deletion proof.
#include "field128.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string_view>
#ifdef NDEBUG
#error This census requires assertions
#endif

namespace {
using namespace std;
using Values = array<F, 10>;
using FieldTable = array<Values, 10>;
int target = 11;
// Necessary number of edges, counted with multiplicity, in the chosen
// triangle shadow on the first s sites. A zero symbol means unassigned.
constexpr int eleven[] = {0, 0, 1, 3, 6, 9, 13, 17, 22, 27, 33};
constexpr int twelve[] = {0, 0, 1, 3, 6, 9, 13, 18, 24, 30, 36};

bool representative(int m) {
    // Site zero in exponent coordinates was shortened out.
    for (int a = 1; a < 16; a += 2) {
        int u = 0;
        for (int i = 1; i < 16; ++i)
            if (m >> i & 1)
                u |= 1 << ((a * i) % 16);
        if (u < m)
            return false;
    }
    return true;
}

struct Counts {
    long long count[11] = {};
    int maxScore[11] = {}, maxComplete[11] = {};
    void record(int s, int score, int complete) {
        maxScore[s] = max(maxScore[s], score);
        maxComplete[s] = max(maxComplete[s], complete);
        assert(s != 4 || score <= 10);
        assert(s != 5 || score <= 16);
        assert(s != 6 || complete < target - 3);
        assert(s != 7 || complete < target - 1);
        assert(s < 8 || s == 10 || complete < target);
    }
};

struct Class {
    F scale;
    int color, hits;
};

// Open addressing. Test the whole field element for equality, including
// when its low bits coincide with those of another prediction.
struct Bucket {
    F value;
    int edges, complete;
};
template <class Entry> struct Predictions {
    int slots[256] = {};
    Entry entries[101];
    int used = 0;
    Entry &lookup(F y) {
        int k = U(y) & 255;
        while (slots[k] && entries[slots[k]].value != y)
            k = (k + 1) & 255;
        if (!slots[k]) {
            slots[k] = ++used;
            entries[used] = {y, 0, 0};
        }
        return entries[slots[k]];
    }
    void addValue(F y, int hits) {
        auto &b = lookup(y);
        if (hits <= 2)
            b.edges += hits;
        if (hits == 2)
            ++b.complete;
    }
};

struct Problem {
    FieldTable loc, inv;
    const F *grid;
    int mask, roots[10];
    Problem(const F *x, int m) : grid(x), mask(m) {
        int E[10], T[5], e = 0, t = 0;
        for (int i = 1; i < 16; i++)
            if (m >> i & 1)
                T[t++] = i;
            else
                E[e++] = i;
        assert(e == 10 && t == 5);
        int a = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                roots[a] = (1 << i) | (1 << j);
                for (int k = 0; k < 10; ++k) {
                    F v = mul(sub(x[E[k]], x[T[i]]), sub(x[E[k]], x[T[j]]));
                    loc[a][k] = v;
                    inv[a][k] = power(v, p - 2);
                    assert(mul(v, inv[a][k]) == 1);
                }
                ++a;
            }
    }

    set<Values> pairs(Counts &stats) const {
        set<Values> level;
        for (int i = 0; i < 10; ++i)
            for (int j = 0; j < i; ++j) {
                map<F, int> ratio;
                for (int a = 0; a < 10; ++a)
                    ++ratio[mul(loc[a][i], inv[a][j])];
                for (auto [q, n] : ratio) {
                    assert(n <= 2);
                    Values v{};
                    v[j] = 1;
                    v[i] = q;
                    level.insert(v);
                    stats.record(2, n, 0);
                }
            }
        return level;
    }

    void extend(const Values &v, int s, set<Values> &next, Counts &stats) const {
        const int *need = target == 11 ? eleven : twelve;
        int sites[10], n = 0;
        for (int i = 0; i < 10; ++i)
            if (v[i])
                sites[n++] = i;
        assert(n + 1 == s);
        Class groups[100];
        int total = 0, score = 0, complete = 0;
        for (int a = 0; a < 10; ++a) {
            int start = total;
            for (int i = 0; i < n; ++i) {
                int j = sites[i];
                F scale = mul(v[j], inv[a][j]);
                int u = start;
                while (u < total && groups[u].scale != scale)
                    ++u;
                if (u == total)
                    groups[total++] = {scale, a, 0};
                int hits = ++groups[u].hits;
                if (hits == 2)
                    ++score;
                if (hits == 3) {
                    score += 2;
                    ++complete;
                }
            }
        }
        // Every new site must join a previous one by an edge. A larger
        // class still supplies predictions even when its score is capped.
        for (int t = 0; t < 10; ++t)
            if (!v[t]) {
                Predictions<Bucket> pred;
                for (int i = 0; i < total; ++i) {
                    auto &g = groups[i];
                    pred.addValue(mul(g.scale, loc[g.color][t]), g.hits);
                }
                for (int b = 1; b <= pred.used; ++b) {
                    auto &h = pred.entries[b];
                    int e = score + h.edges, a = complete + h.complete;
                    if (e < need[s] || target + 2 * a < need[s])
                        continue;
                    stats.record(s, e, a);
                    Values w = v;
                    w[t] = h.value;
                    if (t < sites[0]) {
                        F c = power(w[t], p - 2);
                        for (auto &val : w)
                            val = mul(val, c);
                    }
                    next.insert(w);
                }
            }
    }
    // At the last step all fifteen received values are prescribed.
    // Count distinct quadratics by their entire agreement masks.
    int listSize(const Values &v) const {
        F y[16] = {};
        int u = 0;
        for (int i = 1; i < 16; ++i)
            if (!(mask >> i & 1))
                y[i] = v[u++];
        assert(u == 10);
        set<int> hits;
        for (int i = 1; i < 16; ++i)
            for (int j = 1; j < i; ++j)
                for (int k = 1; k < j; ++k) {
                    int sites[3] = {i, j, k};
                    F c[3];
                    for (int r = 0; r < 3; ++r) {
                        int a = sites[r], b = sites[(r + 1) % 3], d = sites[(r + 2) % 3];
                        c[r] = mul(y[a],
                                   power(mul(sub(grid[a], grid[b]), sub(grid[a], grid[d])), p - 2));
                    }
                    int agrees = 0;
                    for (int t = 1; t < 16; ++t) {
                        F val = 0;
                        for (int r = 0; r < 3; ++r) {
                            int b = sites[(r + 1) % 3], d = sites[(r + 2) % 3];
                            val = add(val,
                                      mul(c[r], mul(sub(grid[t], grid[b]), sub(grid[t], grid[d]))));
                        }
                        if (val == y[t])
                            agrees |= 1 << t;
                    }
                    assert((agrees >> i & 1) && (agrees >> j & 1) && (agrees >> k & 1));
                    if (__builtin_popcount(unsigned(agrees)) >= 5)
                        hits.insert(agrees);
                }
        return int(hits.size());
    }
    void search(Counts &stats) const {
        auto level = pairs(stats);
        stats.count[2] += level.size();
        for (int s = 3; s <= 10 && !level.empty(); ++s) {
            set<Values> next;
            for (auto &v : level)
                extend(v, s, next, stats);
            stats.count[s] += next.size();
            level.swap(next);
            if (s == 10)
                for (const auto &v : level) {
                    int size = listSize(v);
                    cout << "exception mask " << mask << " list " << size << endl;
                    assert(size <= 13);
                }
        }
    }
};

// In a 2-(15,5,2) design each root pair has exactly one neighboring
// quadratic. Grow its scale assignment in the order from the proof.
struct Design {
    const Problem &problem;
    FieldTable ratio[10];
    int disjoint[10] = {};
    int ids[10], largest[11][10];
    Values scales;
    FieldTable values;
    Counts &stats;

    Design(const Problem &problem, Counts &stats) : problem(problem), stats(stats) {
        for (int a = 0; a < 10; ++a) {
            for (int b = 0; b < 10; ++b) {
                if (!(problem.roots[a] & problem.roots[b]))
                    disjoint[a] |= 1 << b;
                for (int j = 0; j < 10; ++j)
                    ratio[a][b][j] = mul(problem.loc[a][j], problem.inv[b][j]);
            }
            assert(__builtin_popcount(unsigned(disjoint[a])) == 3);
        }
    }

    // The first k rows of values are fixed. At each external site, at
    // most three families from a single equal-value class use that site.
    int append(int k, int b, F scale) {
        ids[k] = b;
        scales[k] = scale;
        int score = 0;
        for (int j = 0; j < 10; ++j) {
            F v = mul(scale, problem.loc[b][j]);
            values[k][j] = v;
            int n = 1;
            for (int i = 0; i < k; ++i)
                n += values[i][j] == v;
            int m = max(n, largest[k][j]);
            largest[k + 1][j] = m;
            score += m >= 3 ? 3 : int(m == 2);
        }
        return score;
    }

    struct Scale {
        F value;
        int hits, sources;
    };

    void extend(int k, int selected, int score) {
        constexpr int edges[] = {0, 0, 1, 3, 5, 8, 11, 15, 19, 24, 30};
        ++stats.count[k];
        if (k == 10)
            return;
        for (int b = 0; b < 10; ++b) {
            if (selected >> b & 1)
                continue;
            int required = disjoint[b] & selected;
            Predictions<Scale> pred;
            for (int i = 0; i < k; ++i)
                for (int j = 0; j < 10; ++j) {
                    auto &r = pred.lookup(mul(scales[i], ratio[ids[i]][b][j]));
                    ++r.hits;
                    r.sources |= 1 << ids[i];
                }
            for (int i = 1; i <= pred.used; ++i) {
                const auto &r = pred.entries[i];
                if ((required & r.sources) != required || r.hits < 2 ||
                    score + r.hits < edges[k + 1])
                    continue;
                int next = append(k, b, r.value);
                if (next >= edges[k + 1])
                    extend(k + 1, selected | (1 << b), next);
            }
        }
    }

    void search() {
        fill_n(largest[0], 10, 0);
        append(0, 0, 1);
        for (int b = 1; b < 10; ++b)
            if (disjoint[0] >> b & 1)
                for (int j = 0; j < 10; ++j) {
                    append(1, b, ratio[0][b][j]);
                    // Choose an initial pair with exactly one selected
                    // shared site, even if more equalities are possible.
                    extend(2, 1 | (1 << b), 1);
                }
    }
};
} // namespace

int main(int argc, char **argv) {
    bool design = argc == 2 && string_view(argv[1]) == "--design";
    if (argc == 2 && string_view(argv[1]) == "--twelve")
        target = 12;
    else if (argc != 1 && !design) {
        cerr << "usage: quadratic [--twelve | --design]\n";
        return 2;
    }
    F z = power(5, (p - 1) / 16), x[16];
    assert(power(z, 8) == p - 1);
    for (int i = 0; i < 16; ++i)
        x[i] = power(z, i);
    int cases = 0;
    Counts stats;
    for (int m = 2; m < 65536; m += 2)
        if (__builtin_popcount(unsigned(m)) == 5 && representative(m)) {
            Problem problem(x, m);
            if (design)
                Design(problem, stats).search();
            else
                problem.search(stats);
            ++cases;
            if (cases % 50 == 0)
                cout << "processed " << cases << endl;
        }
    assert(cases == 410);
    if (design) {
        cout << "supports " << cases << "\nfamilies paths\n";
        for (int k = 2; k <= 10; ++k)
            cout << k << " " << stats.count[k] << "\n";
        assert(stats.count[2] == 410 * 30 && stats.count[9] == 0);
        return 0;
    }
    assert(stats.count[10] == (target == 11 ? 9 : 1));
    cout << "supports " << cases << "\nsize assignments score groups\n";
    for (int k = 2; k <= 10; ++k)
        cout << k << " " << stats.count[k] << " " << stats.maxScore[k] << " "
             << stats.maxComplete[k] << "\n";
}
