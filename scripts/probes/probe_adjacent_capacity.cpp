// SPDX-License-Identifier: MIT OR Apache-2.0
// Dual bounds allowing nonuniform assignments of individual tag values.
// See docs/research/proximity-gap/adjacent-anchor-limits.md.
#define SECOND_PRIME
#include "adjacent_labels.hpp"
#include <climits>

namespace {
using namespace std;
struct Family {
    array<Board, 3> boards;
    array<Lookup, 3> lookup;
    array<vector<unsigned>, 3> last;
    vector<unsigned> cost;

    explicit Family(const string &pool, unsigned workers)
        : boards{{Board(0, pool), Board(1, pool), Board(17, pool)}}, cost(3 * stride) {
        for (auto &b : boards) {
            b.rank(workers);
            int a = base(b.anchor);
            last[a].resize(stride, stride);
            unsigned hi = cap;
            require(b.ranked.size() > cap, "short pool");
            while (hi && b.same(b.ranked[hi], b.ranked[hi - 1]))
                --hi;
            lookup[a].init(b, hi);
            unsigned merged = 0;
            // Only odd anchors have a nontrivial stabilizer. At these
            // anchors multiplication by 65 swaps the two sibling nibbles.
            Bits mask = 0;
            for (int j = 3; j < 64; j += 4)
                mask |= atom[j];
            auto turn = [&](unsigned id) {
                Bits v = b.labels[id / 2] & mask;
                unsigned parity = std::popcount(Word(v)) + std::popcount(Word(v >> 64));
                return (id + parity + target(b.anchor) / 2) & 1;
            };
            for (unsigned i = 1; i <= hi; ++i) {
                auto j = b.ranked[i - 1];
                unsigned mate = i;
                if (a) {
                    auto v = b.labels[j / 2];
                    constexpr Bits evens = (~Bits(0)) / 17;
                    auto w = ((v & evens) << 4) | ((v >> 4) & evens);
                    mate = lookup[a].find(w, turn(j));
                    require(mate && mate <= hi, "mate");
                    require(b.same(j, b.ranked[mate - 1]), "pair frequency");
                    require(turn(b.ranked[mate - 1]) == j % 2, "mate phase");
                }
                last[a][i] = min(i, mate);
                if (mate != i)
                    merged++;
                cost[node(a, i)] += orbitSize[a];
            }
            cout << "board " << a << " rank " << hi << " paired " << merged << endl;
        }
    }
    unsigned node(unsigned a, unsigned i) const { return a * stride + last[a][i]; }
};

// A graph edge represents a support orbit. Its incident vertices are
// the orbits of individual tags, with all repetitions kept. Singletons
// need just one counter. A packed edge has up to 16 vertex numbers.
// The first word also stores length-1 and the log of the orbit size.
constexpr unsigned idMask = (1u << 24) - 1;
unsigned length(unsigned word) {
    return 1 + ((word >> 24) & 31);
}
unsigned mass(unsigned word) {
    return 1u << (word >> 29);
}

struct Graph {
    vector<unsigned> weights;
    vector<vector<unsigned>> chunks;

    Graph(const Family &family, unsigned workers) : weights(3 * stride) {
        chunks.resize(3 * workers);
        vector<unsigned> uniqueMass(3 * stride);
        for (auto &b : family.boards) {
            const int a = base(b.anchor);
            auto charts = makeCharts(b.anchor);

            vector<future<void>> jobs;
            for (unsigned tid = 0; tid < workers; ++tid)
                jobs.push_back(async(launch::async, [&, tid] {
                    auto &out = chunks[a * workers + tid];
                    for (unsigned begin = (cap * tid) / workers;
                         begin < (cap * (tid + 1)) / workers; begin += 128) {
                        for (unsigned i = begin + 1;
                             i <= min((cap * (tid + 1)) / workers, begin + 128); ++i) {
                            if (family.last[a][i] > cap)
                                continue;
                            auto vertex = family.node(a, i);
                            unsigned id = b.ranked[i - 1], done = 0;
                            b.each(id, [&](Bits prefix, const vector<Bits> &tails) {
                                alignas(16) array<Bits, numAnchors> ps{};
                                array<unsigned, numAnchors> pe{};
                                for (Bits m = prefix; m; m &= m - 1) {
                                    int j = low(m);
                                    for (unsigned l = 0; l < numAnchors; l++) {
                                        ps[l] += charts[l].add[j];
                                        pe[l] += charts[l].exp[j];
                                    }
                                }
                                for (Bits tail : tails) {
                                    ++done;
                                    Bits set = prefix | tail;
                                    auto ss = ps;
                                    auto ee = pe;
                                    for (Bits m = tail; m; m &= m - 1) {
                                        int j = low(m);
                                        for (unsigned l = 0; l < numAnchors; l++) {
                                            ss[l] += charts[l].add[j];
                                            ee[l] += charts[l].exp[j];
                                        }
                                    }
                                    unsigned stab = 0, sameVertex = 0;
                                    bool pick = true;
                                    array<unsigned, numAnchors> list{};
                                    unsigned cnt = 0;
                                    // Choose the smallest vertex, then the least
                                    // normalized support mask realizing it.
                                    for (unsigned l = 0; l < numAnchors && pick; l++) {
                                        int dest = base(charts[l].a);
                                        unsigned row =
                                            family.lookup[dest].find(ss[l], (ee[l] >> 7) & 1);
                                        if (charts[l].a == rep[a])
                                            require(row == i, "own rank");
                                        if (!row)
                                            continue;
                                        unsigned v = family.node(dest, row);
                                        if (v < vertex) {
                                            pick = false;
                                            break;
                                        }
                                        if (v == vertex) {
                                            if (sameVertex++)
                                                list[cnt++] = v;
                                            Bits x = 0, xx = 0;
                                            for (Bits q = set; q; q &= q - 1) {
                                                auto j = charts[l].exp[low(q)];
                                                x |= Bits(1) << j;
                                                if (a)
                                                    xx |= Bits(1) << ((65 * j) % 128);
                                            }
                                            if (x < set || (a && xx < set)) {
                                                pick = false;
                                                break;
                                            }
                                            stab += int(x == set) + int(a && xx == set);
                                        } else
                                            list[cnt++] = v;
                                    }
                                    if (!pick)
                                        continue;
                                    require(stab > 0 && 8 % stab == 0, "stabilizer");
                                    unsigned w = 8 / stab;
                                    if (!cnt) {
                                        uniqueMass[a * stride + i] += w;
                                        continue;
                                    }
                                    sort(list.begin(), list.begin() + cnt);

                                    out.push_back(vertex | (cnt << 24) |
                                                  (unsigned(__builtin_ctz(w)) << 29));
                                    out.insert(out.end(), list.begin(), list.begin() + cnt);
                                }
                            });
                            require(done == b.frequency[id], "graph population");
                        }
                    }
                }));
            for (auto &job : jobs)
                job.get();
            cout << "graph complete " << a << endl;
            for (unsigned i = 1; i <= cap; i++)
                if (family.last[a][i] <= cap)
                    weights[family.node(a, i)] += uniqueMass[a * stride + i];
        }
    }
    Word total(const Family &g) const {
        vector<Word> per(weights.begin(), weights.end());
        Word n = accumulate(weights.begin(), weights.end(), Word(0));
        Word m = 0;
        for (auto &chunk : chunks)
            for (size_t p = 0; p < chunk.size();) {
                auto h = chunk[p], len = length(h), w = mass(h);
                n += w;
                for (unsigned j = 0; j < len; j++)
                    per[chunk[p + j] & idMask] += w;
                p += len;
            }
        for (auto &b : g.boards) {
            int a = base(b.anchor);
            unsigned lo = INT_MAX;
            for (unsigned i = 1; i <= cap; i++) {
                if (g.last[a][i] != i)
                    continue;
                auto v = g.node(a, i);
                require(per[v] == Word(g.cost[v]) * b.frequency[b.ranked[i - 1]],
                        "incidence total");
                m += per[v];
                lo = min(lo, b.frequency[b.ranked[i - 1]]);
            }
            require(lo == (a ? 62u : 70u), "cutoff changed");
            cout << "type " << a << " bottom " << lo << endl;
        }
        cout << "incidences " << m << " supports " << n << endl;
        require(n == 2759171787ULL && m == 3790338464ULL, "population");
        return n;
    }
    // Weight each orbit by an integer grant between zero and its cardinality.
    // Mutually competing tags draw on separate capacities, even if their
    // frequencies agree and the original greedy search ranked them together.
    Word assigned(const Family &g, unsigned price) const {
        vector<unsigned> slack(weights.size());
        Word credited = 0;
        for (unsigned v = 0; v < weights.size(); v++) {
            unsigned budget = price * g.cost[v], grant = min(budget, weights[v]);
            slack[v] = budget - grant;
            credited += grant;
        }
        for (unsigned pass = 2; pass <= 4; pass++) {
            for (auto &chunk : chunks)
                for (unsigned p = 0; p < chunk.size();) {
                    unsigned h = chunk[p], len = length(h), q = p + len;
                    if (min(4u, len) == pass) {
                        unsigned grant = mass(h);
                        for (unsigned i = p; i < q && grant;) {
                            unsigned j = i + 1, v = chunk[i] & idMask;
                            while (j < q && chunk[j] == v)
                                ++j;
                            grant = min(grant, slack[v] / (j - i));
                            i = j;
                        }
                        if (grant) {
                            for (unsigned i = p; i < q; i++) {
                                auto v = chunk[i] & idMask;
                                require(slack[v] >= grant, "negative capacity");
                                slack[v] -= grant;
                            }
                            credited += grant;
                        }
                    }
                    p = q;
                }
        }
        return credited;
    }
};
} // namespace
int main(int argc, char **argv) try {
    require(argc == 2, "usage: capacity POOL_PREFIX");
    require(std::endian::native == std::endian::little, "little-endian host required");
    unsigned workers = 2;
    walk(32);
    require(leafNo == 32, "tree");
    for (int j = 0; j < 128; j++)
        if (j % 16 < 2)
            anchors.push_back(j);
    const Family family(argv[1], workers);
    Graph graph(family, workers);
    Word n = graph.total(family);
    for (auto [price, gain] : vector<pair<unsigned, unsigned>>{{89, 15}, {62, 6}}) {
        auto credit = graph.assigned(family, price);
        Word limit = n - credit + Word(price) * (15 * fibre + 1) / gain;
        require(credit == (gain == 15 ? 2440032828ULL : 2075666714ULL), "credit sum");
        require(limit == (gain == 15 ? 1065725076ULL : 1983739323ULL), "allocation bound");
        require(limit <= (Word(1) << (gain == 15 ? 30 : 31)), "insufficient bound");
        std::cout << "price " << price << " gain " << gain << " assigned " << credit << " cap "
                  << limit << std::endl;
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
