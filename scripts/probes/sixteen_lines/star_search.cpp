// Exclude the four-star cases of line-stars.md over F_(2^128-159).
#include "../sixteen_cubics/field128.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <utility>

#ifdef NDEBUG
#error "This verifier requires assertions"
#endif

namespace {
using Row = std::array<F, 16>;
Row x{}, inv[16]{};

namespace leaves {
// Subtract the line through the leaves. Pair slopes at each of its three
// anchors, building just the component of the normalized site 2.
constexpr int anchors[] = {1, 8, 9};
constexpr int sites[] = {2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15};
long long nodes = 0, closed[13]{};
std::set<Row> full;

void inspect(const Row &y) {
    // The centre 0 is still missing. Check every triple on the other sites.
    int hits = 0;
    for (int a = 1; a < 16; ++a)
        for (int b = a + 1; b < 16; ++b)
            for (int c = b + 1; c < 16; ++c)
                hits += mul(sub(y[b], y[a]), sub(x[c], x[a]))
                     == mul(sub(y[c], y[a]), sub(x[b], x[a]));
    assert(hits == 19);
    assert(full.insert(y).second);
}

// All assigned ordinates on 'sites' are nonzero, so zero marks an unused site.
void visit(Row &y, int count) {
    ++nodes;
    std::array<F, 36> demands[16];
    int size[16]{}, total = 0;
    for (int q : anchors) {
        Row slopes{};
        for (int i : sites)
            if (y[i])
                slopes[i] = mul(y[i], inv[i][q]);
        for (int i : sites) {
            if (!y[i])
                continue;
            int matches = 0;
            for (int j : sites)
                matches += slopes[i] == slopes[j];
            if (matches > 2)
                return;
            if (matches == 1) {
                ++total;
                for (int j : sites)
                    if (!y[j])
                        demands[j][size[j]++] = mul(slopes[i], sub(x[j], x[q]));
            }
        }
    }
    if (!total) {
        ++closed[count];
        if (count == 12)
            inspect(y);
        return;
    }

    // A future ordinate at j can match at most the largest number of equal
    // demands on j. The first demand in every array is from the same open slope.
    int capacity = 0;
    Row first{};
    for (int j : sites) {
        if (y[j])
            continue;
        assert(size[j] == total);
        first[j] = demands[j][0];
        std::sort(demands[j].begin(), demands[j].begin() + total);
        int best = 1, run = 1;
        for (int k = 1; k < total; ++k) {
            run = demands[j][k] == demands[j][k - 1] ? run + 1 : 1;
            best = std::max(best, run);
        }
        capacity += best;
    }
    if (capacity < total)
        return;
    for (int j : sites) {
        if (y[j])
            continue;
        y[j] = first[j];
        assert(y[j]);
        visit(y, count + 1);
        y[j] = 0;
    }
}

void verify() {
    Row y{};
    y[2] = 1;
    visit(y, 1);
    std::cout << "Three-anchor nodes " << nodes << '\n';
    for (int i = 1; i <= 12; ++i) {
        if (closed[i])
            std::cout << "Closed at " << i << " sites " << closed[i] << '\n';
        assert(i == 8 || i == 12 || !closed[i]);
    }
    assert(nodes == 90731 && closed[8] == 7 && closed[12] == 8 && full.size() == 8);
    std::cout << "Each full assignment has 19 collinear triples away from 0.\n";
}
} // namespace leaves

namespace completion {
using Graph = std::array<unsigned, 16>;
using Triple = std::array<int, 3>;
Row rows[16][16][16]{};
Graph ordinary{};
long long cases = 0, nodes = 0, generators = 0, ranks[17]{};

struct Basis {
    Row b[16]{};
    int rank = 0;

    // b[j] is either zero or has first nonzero entry in column j.
    void insert(Row r) {
        for (int j = 0; j < 16; ++j) {
            if (!r[j])
                continue;
            if (!b[j][j]) {
                b[j] = r;
                ++rank;
                return;
            }
            // Scale by the pivot instead of computing its inverse.
            for (int k = j + 1; k < 16; ++k)
                r[k] = sub(mul(b[j][j], r[k]), mul(r[j], b[j][k]));
            r[j] = 0;
        }
    }

    Row generator() const {
        assert(rank == 15);
        Row y{};
        for (int j = 15; j >= 0; --j) {
            if (!b[j][j]) {
                y[j] = 1;
                continue;
            }
            // Solve row j while multiplying the higher coordinates by its pivot.
            for (int k = j + 1; k < 16; ++k) {
                y[j] = sub(y[j], mul(b[j][k], y[k]));
                y[k] = mul(y[k], b[j][j]);
            }
        }
        assert(y != Row{});
        for (const Row &r : b) {
            F dot = 0;
            for (int k = 0; k < 16; ++k)
                if (r[k])
                    dot = add(dot, mul(r[k], y[k]));
            assert(!dot);
        }
        return y;
    }
};

bool has_pattern(const Row &y) {
    for (int i = 0; i < 16; ++i) {
        std::array<std::pair<F, int>, 15> slopes;
        int n = 0;
        for (int j = 0; j < 16; ++j)
            if (j != i)
                slopes[n++] = {mul(sub(y[j], y[i]), inv[j][i]), j};
        std::sort(slopes.begin(), slopes.end());
        for (int a = 0, b; a < 15; a = b) {
            b = a + 1;
            while (b < 15 && slopes[b].first == slopes[a].first)
                ++b;
            for (int k = a; k < b; ++k)
                if (b - a != (ordinary[i] & (1u << slopes[k].second) ? 1 : 2))
                    return false;
        }
    }
    return true;
}

void cover(Basis &basis, Graph &available, Triple t) {
    std::sort(t.begin(), t.end());
    assert(t[0] < t[1] && t[1] < t[2]);
    for (int i : t)
        for (int j : t)
            if (i != j) {
                assert(available[i] & (1u << j));
                available[i] ^= 1u << j;
            }
    basis.insert(rows[t[0]][t[1]][t[2]]);
}

void visit(const Basis &basis, const Graph &available) {
    ++nodes;
    if (basis.rank == 16)
        return;
    if (basis.rank == 15) {
        ++generators;
        assert(!has_pattern(basis.generator()));
        return;
    }
    // Choose a pair with fewest legal third sites and try them all.
    int a = -1, b = -1, best = 17;
    unsigned options = 0;
    for (int i = 0; i < 16; ++i)
        for (int j = i + 1; j < 16; ++j) {
            if (!(available[i] & (1u << j)))
                continue;
            unsigned common = available[i] & available[j];
            if (!common)
                return;
            int count = __builtin_popcount(common);
            if (count < best) {
                a = i;
                b = j;
                options = common;
                best = count;
            }
        }
    // A complete pair partition at lower rank would remain unresolved.
    assert(a != -1);
    for (; options; options &= options - 1) {
        Basis next = basis;
        Graph graph = available;
        cover(next, graph, {a, b, __builtin_ctz(options)});
        visit(next, graph);
    }
}

void verify(std::istream &in) {
    for (int a = 0; a < 16; ++a)
        for (int b = a + 1; b < 16; ++b)
            for (int c = b + 1; c < 16; ++c) {
                Row &r = rows[a][b][c];
                r[a] = sub(x[b], x[c]);
                r[b] = sub(x[c], x[a]);
                r[c] = sub(x[a], x[b]);
            }
    while (in >> std::ws && !in.eof()) {
        ordinary = {};
        unsigned used = 0;
        Triple triples[12];
        int m = 0;
        for (int s = 0; s < 4; ++s) {
            // A star record gives h, a, b, c and the third sites for ab, ac, bc.
            int h, a, b, c, d, e, f;
            assert(in >> h >> a >> b >> c >> d >> e >> f);
            for (int i : {h, a, b, c, d, e, f})
                assert(0 <= i && i < 16);
            for (int i : {h, a, b, c})
                used |= 1u << i;
            for (int i : {a, b, c}) {
                ordinary[i] |= 1u << h;
                ordinary[h] |= 1u << i;
            }
            triples[m++] = {a, b, d};
            triples[m++] = {a, c, e};
            triples[m++] = {b, c, f};
        }
        assert(used == 0xffff);
        Graph available;
        for (int i = 0; i < 16; ++i)
            available[i] = 0xffff ^ (1u << i) ^ ordinary[i];
        Basis basis;
        for (int i : {0, 1}) {
            Row pin{};
            pin[i] = 1;
            basis.insert(pin);
        }
        for (Triple t : triples)
            cover(basis, available, t);
        ++cases;
        ++ranks[basis.rank];
        visit(basis, available);
    }
    assert(in.eof() && !in.bad());
    std::cout << "Seeds " << cases << ", nodes " << nodes
              << ", generators " << generators << '\n';
    for (int i = 0; i < 17; ++i)
        if (ranks[i])
            std::cout << "Rank " << i << " at " << ranks[i] << " seeds\n";
    assert(cases == 415932 && nodes == 1387185 && generators == 643969);
    assert(ranks[12] == 3995 && ranks[13] == 41106 && ranks[14] == 370831);
}
} // namespace completion
} // namespace

int main(int argc, char **argv) {
    if (argc != 2) { std::cerr << "usage: star_search <input-file>\n"; return 2; }
    std::ifstream in(argv[1]);
    if (!in) { std::cerr << "usage: star_search <input-file> (cannot open " << argv[1] << ")\n"; return 2; }
    F z = power(5, (p - 1) / 16);
    assert(power(z, 8) == p - 1);
    for (int i = 0; i < 16; ++i)
        x[i] = power(z, i);
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            if (i != j)
                inv[i][j] = power(sub(x[i], x[j]), p - 2);
    leaves::verify();
    completion::verify(in);
    std::cout << "No four-star configuration.\n";
}
