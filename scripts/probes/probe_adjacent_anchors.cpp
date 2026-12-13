// SPDX-License-Identifier: MIT OR Apache-2.0
// Build the two selections and check the full multiplicity counts.
#include "adjacent_labels.hpp"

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
            for (unsigned i = hi; i > 0; --i) {
                last[a][i] = (i < hi && b.same(b.ranked[i - 1], b.ranked[i]) ? last[a][i + 1] : i);
                cost[node(a, i)] += orbitSize[a];
            }
            lookup[a].init(b, hi);
        }
    }
    unsigned node(unsigned a, unsigned i) const { return a * stride + last[a][i]; }
};

// A graph edge represents a support orbit. Its incident vertices are
// the distinct groups of modes that can serve this orbit. Singletons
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
    vector<unsigned> weights, edges;

    Graph(const Family &family, unsigned workers) : weights(3 * stride) {
        vector<vector<unsigned>> chunks(workers);
        vector<unsigned> uniqueMass(3 * stride);
        for (auto &b : family.boards) {
            const int a = base(b.anchor);
            auto charts = makeCharts(b.anchor);
            atomic<unsigned> next{0};
            vector<future<void>> jobs;
            for (unsigned tid = 0; tid < workers; ++tid)
                jobs.push_back(async(launch::async, [&, tid] {
                    auto &out = chunks[tid];
                    for (unsigned begin; (begin = next.fetch_add(128)) < cap;) {
                        for (unsigned i = begin + 1; i <= min(cap, begin + 128); ++i) {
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
                                    unsigned stab = 0;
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
                                    cnt = unsigned(unique(list.begin(), list.begin() + cnt) -
                                                   list.begin());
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
            for (unsigned i = 1; i <= cap; i++)
                if (family.last[a][i] <= cap)
                    weights[family.node(a, i)] += uniqueMass[a * stride + i];
        }
        size_t entries = 0;
        for (auto &chunk : chunks)
            entries += chunk.size();
        require(entries < 1u << 30, "unexpected number of edges");
        edges.reserve(entries);
        for (auto &chunk : chunks)
            edges.insert(edges.end(), chunk.begin(), chunk.end());
    }

    Selection greedy(const Family &family) const {
        // Graph construction is an optimization only. The independent
        // multiplicity count below validates the selected modes directly.
        vector<unsigned> off(weights.size() + 1), score = weights, ids(edges.size());
        for (unsigned v : edges)
            off[1 + (v & idMask)]++;
        partial_sum(off.begin(), off.end(), off.begin());
        auto cursor = off;
        for (unsigned p = 0; p < edges.size(); p += length(edges[p])) {
            for (unsigned k = p; k < p + length(edges[p]); k++) {
                unsigned v = edges[k] & idMask;
                ids[cursor[v]++] = p;
                score[v] += mass(edges[p]);
            }
        }
        // Ratios are integral after multiplication by 96. Priorities
        // only decrease. The second key breaks ties deterministically.
        priority_queue<pair<unsigned, int>> q;
        auto priority = [&](unsigned i) { return score[i] * (96 / family.cost[i]); };
        for (unsigned i = 0; i < score.size(); i++)
            if (family.cost[i]) {
                require(96 % family.cost[i] == 0, "cost scale");
                q.emplace(priority(i), -int(i));
            }
        Selection chosen(weights.size()), covered(edges.size());
        array<unsigned, 3> used{};
        Word count = 0;
        while (!q.empty()) {
            auto [upper, neg] = q.top();
            q.pop();
            unsigned i = unsigned(-neg), a = i / stride, c = family.cost[i];
            if (used[a] + c > orbitSize[a] * (fibre / gain) ||
                used[0] + used[1] + used[2] + c > (15 * fibre + 1) / gain)
                continue;
            if (priority(i) != upper) {
                q.emplace(priority(i), neg);
                continue;
            }
            require(upper > 0 && !chosen[i], "ineligible winner");
            chosen[i] = 1;
            count += score[i];
            used[a] += c;
            for (unsigned z = off[i]; z < off[i + 1]; z++) {
                unsigned p = ids[z], w = mass(edges[p]);
                if (covered[p])
                    continue;
                covered[p] = 1;
                for (unsigned k = p; k < p + length(edges[p]); k++) {
                    unsigned v = edges[k] & idMask;
                    if (!chosen[v]) {
                        require(score[v] >= w, "negative marginal count");
                        score[v] -= w;
                    }
                }
            }
        }
        require(count == answer, "greedy count changed");
        cout << "Greedy orbit union " << count << endl;
        return chosen;
    }
};

// Recount without using a graph edge, stabilizer, ownership order or weight.
// For every selected mode, reconstruct its root sets and test their labels
// at every anchor. A support with j hits contributes j incidences.
void recount(const Family &family, const Selection &chosen, unsigned workers) {
    array<Word, numAnchors + 1> hist{};
    unsigned totalLabels = 0;
    for (const auto &b : family.boards) {
        const int kind = base(b.anchor);
        auto charts = makeCharts(b.anchor);
        const unsigned copies = orbitSize[kind];
        unsigned slots = 0;
        for (unsigned i = 1; i <= cap; i++) {
            if (family.last[kind][i] <= cap && chosen[family.node(kind, i)])
                slots++;
        }
        require(slots == selected[kind] && slots * gain <= fibre, "single fibre capacity");
        totalLabels += copies * slots;
        atomic<unsigned> next{0};
        vector<future<array<Word, numAnchors + 1>>> threads;
        for (unsigned w = 0; w < workers; w++)
            threads.push_back(async(launch::async, [&]() {
                array<Word, numAnchors + 1> own{};
                for (unsigned start; (start = next.fetch_add(128)) < cap;) {
                    for (unsigned i = start + 1; i <= min(start + 128, cap); i++) {
                        if (family.last[kind][i] > cap || !chosen[family.node(kind, i)])
                            continue;
                        unsigned id = b.ranked[i - 1], total = 0;
                        if (gain == 14)
                            require(b.frequency[id] >= 85, "larger dictionary inclusion");
                        b.each(id, [&](Bits p, const vector<Bits> &tails) {
                            alignas(16) array<Bits, numAnchors> pre{};
                            array<unsigned, numAnchors> ex{};
                            for (Bits u = p; u; u &= u - 1) {
                                int j = low(u);
                                for (unsigned l = 0; l < numAnchors; l++) {
                                    pre[l] += charts[l].add[j];
                                    ex[l] += charts[l].exp[j];
                                }
                            }
                            for (auto q : tails) {
                                ++total;
                                auto v = pre;
                                auto r = ex;
                                for (Bits u = q; u; u &= u - 1) {
                                    int j = low(u);
                                    for (unsigned l = 0; l < numAnchors; l++) {
                                        v[l] += charts[l].add[j];
                                        r[l] += charts[l].exp[j];
                                    }
                                }
                                unsigned m = 0;
                                for (unsigned l = 0; l < numAnchors; l++) {
                                    int a = base(charts[l].a);
                                    require((r[l] & 127) == target(rep[a]), "off phase");
                                    auto y = family.lookup[a].find(v[l], (r[l] >> 7) & 1);
                                    if (charts[l].a == rep[kind])
                                        require(i == y, "self");
                                    if (y && chosen[family.node(a, y)])
                                        m++;
                                }
                                require(m != 0, "empty hit");
                                own[m]++;
                            }
                        });
                        require(b.frequency[id] == total, "population");
                    }
                }
                return own;
            }));
        Word sum = 0;
        for (auto &job : threads) {
            auto own = job.get();
            for (unsigned j = 1; j <= numAnchors; j++) {
                hist[j] += copies * own[j];
                sum += own[j];
            }
        }
        require(sum == visits[kind], "incidences");
        cout << "Representative " << rep[kind] << ", " << slots << " labels, " << sum
             << " incidences" << endl;
    }
    require(totalLabels == totalSlots && totalLabels * gain + fibre - 1 <= numAnchors * fibre,
            "total capacity");
    Word distinct = 0;
    cout << "Multiplicity, incidence count, distinct supports\n";
    for (unsigned j = 1; j <= numAnchors; j++) {
        require(hist[j] == expected[j] && hist[j] % j == 0, "multiplicity histogram");
        cout << j << " " << hist[j] << " " << hist[j] / j << '\n';
        distinct += hist[j] / j;
    }
    require(distinct == answer && distinct > budget, "budget");
    cout << "Recounted union " << distinct << ", excess " << distinct - budget << endl;
}
} // namespace

int main(int argc, char **argv) try {
    require(argc == 5, "usage: census POOL_PREFIX WORKERS build|replay SELECTION");
    require(std::endian::native == std::endian::little, "little-endian host required");
    const std::string arg(argv[2]);
    require(arg.size() == 1 && arg[0] >= '1' && arg[0] <= '4', "worker count");
    const unsigned workers = unsigned(arg[0] - '0');
    walk(32);
    require(leafNo == 32, "bad tree");
    for (int a = 0; a < N; ++a)
        if (a % 16 == 0 || a % 16 == 1)
            anchors.push_back(a);
    require(anchors.size() == numAnchors, "reserved fibres");
    const Family family(argv[1], workers);
    Selection chosen(3 * stride);
    if (std::string(argv[3]) == "build") {
        chosen = Graph(family, workers).greedy(family);
        std::ofstream out(argv[4], std::ios::binary);
        require(bool(out.write(reinterpret_cast<const char *>(chosen.data()), chosen.size())),
                "save");
    } else {
        require(std::string(argv[3]) == "replay", "expected build or replay");
        std::ifstream in(argv[4], std::ios::binary);
        require(bool(in.read(reinterpret_cast<char *>(chosen.data()), chosen.size())),
                "missing selection");
        require(in.peek() == std::char_traits<char>::eof(), "trailing selection data");
    }
    for (unsigned i = 0; i < chosen.size(); ++i)
        require(!chosen[i] || (chosen[i] == 1 && family.cost[i]), "unknown selected mode");
    recount(family, chosen, workers);
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
