// SPDX-License-Identifier: MIT OR Apache-2.0
// Exact counts of signed locator classes and their overlap on 128 sites.
// See docs/research/proximity-gap/adjacent-anchors.md for the proof.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <fstream>
#include <future>
#include <iostream>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Bits = unsigned __int128;
using Word = std::uint64_t;
using Key = std::uint32_t;
constexpr int N = 128, degree = 9;
constexpr unsigned fibre = 1u << 23, numAnchors = 16;
#ifdef SECOND_PRIME
constexpr unsigned cap = 2400000, gain = 5, totalSlots = 25165824;
constexpr Word answer = 2209948679ULL, budget = Word(1) << 31;
constexpr std::array<unsigned, 2> poolSize{1901224, 1605591};
constexpr std::array<unsigned, 3> selected{1602185, 1551688, 1535398};
constexpr std::array<Word, 3> visits{175938129, 162630442, 161325401};
constexpr std::array<Word, numAnchors + 1> expected{
    0,       1843302220, 571718008, 162635460, 65373576, 27491140, 14979072, 7907004, 4643480,
    2276928, 1367200,    748924,    468408,    225472,   132552,   40080,    18880};
#else
constexpr unsigned cap = 1100000, gain = 14, totalSlots = 8987792;
constexpr Word answer = 1089949296ULL, budget = Word(1) << 30;
constexpr std::array<unsigned, 2> poolSize{785376, 720157};
constexpr std::array<unsigned, 3> selected{599186, 531183, 517393};
constexpr std::array<Word, 3> visits{83992013, 74276311, 72744817};
constexpr std::array<Word, numAnchors + 1> expected{
    0,      956844620, 216824424, 50179308, 21813772, 7643600, 3430764, 1407364, 911704,
    430056, 269680,    120692,    76752,    30784,    25088,   6120,    5888};
#endif
constexpr unsigned stride = cap + 1;
using Selection = std::vector<unsigned char>;
constexpr unsigned modMask = 2 * N - 1;

void require(bool ok, const char *message) {
    if (!ok)
        throw std::runtime_error(message);
}
int low(Bits x) {
    return Word(x) ? __builtin_ctzll(Word(x)) : 64 + __builtin_ctzll(Word(x >> 64));
}
std::array<Bits, N> atom{};
std::array<std::array<int, 2>, 4> roots{};
int leafNo = 0;
Bits walk(int j) {
    Bits val;
    if (j % 2)
        val = Bits(1) << (4 * leafNo++);
    else {
        int pos = leafNo;
        val = walk(j / 2);
        val += walk((N - j) / 2);
        if (j % 16 == 8)
            roots[pos / 8] = {j, N - j};
    }
    return atom[j] = atom[N - j] = val;
}

std::vector<int> anchors;
constexpr int residue = 3;
constexpr std::array<unsigned, 3> rep{0, 1, 17};
constexpr std::array<unsigned, 3> orbitSize{8, 4, 4};
unsigned base(int a) {
    return a % 16 == 0 ? 0 : (a % 32 == 1 ? 1 : 2);
}
unsigned target(int a) {
    return (residue + degree * (N - a)) % N;
}
bool blocked(int x) {
    return std::find(anchors.begin(), anchors.end(), x) != anchors.end();
}
template <class F> void parallel(unsigned workers, unsigned jobs, F visit) {
    std::atomic<unsigned> next{0};
    std::vector<std::future<void>> tasks;
    for (unsigned w = 0; w < workers; w++)
        tasks.push_back(std::async(std::launch::async, [&]() {
            for (unsigned begin; (begin = next.fetch_add(64)) < jobs;) {
                for (unsigned i = begin; i < std::min(jobs, begin + 64); ++i)
                    visit(i);
            }
        }));
    for (auto &t : tasks)
        t.get();
}

struct alignas(16) Part {
    Bits sites = 0;
    unsigned size = 0, sum = 0;
    Part operator+(const Part &b) const {
        return {sites | b.sites, size + b.size, (sum + b.sum) & modMask};
    }
};
struct Local {
    std::vector<Part> all;
    std::unordered_map<unsigned, std::vector<Bits>> lookup;
    unsigned minimum = degree + 1;
    void add(Part p) {
        if (p.size <= degree) {
            all.push_back(p);
            minimum = std::min(minimum, p.size);
            lookup[p.size * 256 + p.sum].push_back(p.sites);
        }
    }
};
struct Board {
    int anchor;
    std::vector<Bits> labels;
    std::array<std::unordered_map<Key, Local>, 4> pieces;
    std::vector<unsigned> frequency;
    std::vector<unsigned> ranked;
    Board(int a, const std::string &name) : anchor(a) {
        std::ifstream f(name + std::to_string(a % 2) + ".dat", std::ios::binary);
        require(bool(f), "missing pool");
        Bits v = 0;
        while (f.read(reinterpret_cast<char *>(&v), 16)) {
            labels.push_back(v);
            for (int h = 0; h < 4; h++)
                pieces[h].try_emplace(Key(v >> (32 * h)));
        }
        require(f.eof() && !f.gcount() && labels.size() == poolSize[a % 2], "malformed pool");
        for (int h = 0; h < 4; h++)
            build(h);
    }
    // The four chunks each have eight leaves. Their children contain
    // at most fourteen available roots apiece.
    void build(int h) {
        std::array<std::vector<int>, 2> sides;
        std::array<std::unordered_map<Key, std::vector<Part>>, 2> half;
        for (int j = 1; j < N; j++)
            if (j % 8 && !blocked((j + anchor) % N) && low(atom[j]) / 32 == h)
                sides[(low(atom[j]) / 16) % 2].push_back(j);
        for (int s = 0; s < 2; s++) {
            require(sides[s].size() <= 14, "half-tree size");
            for (unsigned mask = 0; mask < (1u << sides[s].size()); mask++) {
                if (__builtin_popcount(mask) > degree)
                    continue;
                Part a;
                Bits sig = 0;
                for (unsigned m = mask; m; m &= m - 1) {
                    int j = sides[s][__builtin_ctz(m)];
                    a = a + Part{Bits(1) << j, 1, unsigned(j)};
                    sig += atom[j];
                }
                half[s][Key(sig >> (32 * h))].push_back(a);
            }
        }
        std::vector<Part> heads(1);
        for (int j : roots[h])
            if (!blocked((j + anchor) % N)) {
                auto b = heads;
                for (auto x : b)
                    heads.push_back(x + Part{Bits(1) << j, 1, unsigned(j)});
            }
        for (auto &[v, out] : pieces[h]) {
            for (auto x : heads) {
                bool ok = true;
                for (int i = 0; i < 8; ++i)
                    if (((v >> (4 * i)) & 15) < x.size)
                        ok = false;
                if (!ok)
                    continue;
                Key a = v - x.size * 0x11111111U;
                auto l = half[0].find(a & 0xffff), r = half[1].find(a & 0xffff0000);
                if (l == half[0].end() || r == half[1].end())
                    continue;
                for (auto y : l->second)
                    for (auto z : r->second)
                        out.add(x + y + z);
            }
            require(!out.all.empty(), "unattainable subtree");
        }
    }
    // Enumerate a signed mode exactly. Look up the fourth part by
    // remaining size and exponent sum after choosing the other three.
    template <class F> void each(unsigned id, F visit) const {
        Bits sig = labels[id / 2];
        std::array<const Local *, 4> data;
        for (int i = 0; i < 4; ++i)
            data[i] = &pieces[i].at(Key(sig >> (32 * i)));
        std::sort(data.begin(), data.end(),
                  [](auto a, auto b) { return a->all.size() < b->all.size(); });
        unsigned b0 = target(anchor) + (id % 2) * 128;
        for (const auto &x : data[0]->all) {
            if (x.size + data[1]->minimum + data[2]->minimum + data[3]->minimum > degree)
                continue;
            for (const auto &y : data[1]->all) {
                auto w = x + y;
                if (w.size + data[2]->minimum + data[3]->minimum > degree)
                    continue;
                for (const auto &z : data[2]->all) {
                    auto u = w + z;
                    if (u.size + data[3]->minimum > degree)
                        continue;
                    unsigned key = (degree - u.size) * 256 + ((b0 - u.sum) & modMask);
                    auto it = data[3]->lookup.find(key);
                    if (it != data[3]->lookup.end())
                        visit(u.sites, it->second);
                }
            }
        }
    }
    // Multiplication by 65 swaps the two leaves of each sibling pair.
    Bits canonical(unsigned id) const {
        Bits s = labels[id / 2];
        if (anchor == 0)
            return s;
        constexpr Bits evens = (~Bits(0)) / 17;
        Bits other = ((s & evens) << 4) | ((s >> 4) & evens);
        return std::min(s, other);
    }
    bool same(unsigned i, unsigned j) const {
        return frequency[i] == frequency[j] && canonical(i) == canonical(j);
    }
    // Ties on population and the canonical signature are indivisible.
    void rank(unsigned workers) {
        unsigned m = 2 * labels.size();
        frequency.resize(m);
        ranked.resize(m);
        std::iota(ranked.begin(), ranked.end(), 0);
        parallel(workers, m, [&](unsigned j) {
            each(j, [&](Bits, const std::vector<Bits> &rest) { frequency[j] += rest.size(); });
        });
        std::sort(ranked.begin(), ranked.end(), [&](unsigned i, unsigned j) {
            if (frequency[i] != frequency[j])
                return frequency[i] > frequency[j];
            if (canonical(i) != canonical(j))
                return canonical(i) < canonical(j);
            return i < j;
        });
    }
};
struct alignas(16) Chart {
    unsigned a;
    alignas(16) std::array<Bits, N> add{};
    std::array<unsigned, N> exp{};
};
using Charts = std::vector<Chart>;
Charts makeCharts(int src) {
    Charts charts;
    for (int a : anchors) {
        unsigned u = 1;
        for (; u < N; u += 16)
            if (u * target(a) % N == target(rep[base(a)]))
                break;
        require(u < N, "chart not in orbit");
        Chart table;
        table.a = a;
        for (int j = 0; j < N; ++j) {
            unsigned k = (u * (j + src + N - a)) % N;
            table.exp[j] = k;
            table.add[j] = atom[k];
            require(blocked((j + src) % N) == blocked((k + rep[base(a)]) % N), "noninvariant pool");
        }
        charts.push_back(table);
    }
    return charts;
}
struct alignas(16) Mode {
    Bits sig = 0;
    std::array<unsigned, 2> id{};
};
struct Lookup {
    std::vector<Mode> table;
    unsigned mask = 0;
    unsigned pos(Bits v) const {
        Word h = Word(v) ^ Word(v >> 64) * 0x9e3779b97f4a7c15ULL;
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
        unsigned i = (h ^ (h >> 31)) & mask;
        while (table[i].sig && table[i].sig != v)
            i = (i + 1) & mask;
        return i;
    }
    void init(const Board &b, unsigned limit) {
        unsigned size = 1;
        while (2 * size < 3 * limit)
            size *= 2;
        table.resize(size);
        mask = size - 1;
        for (unsigned i = 0; i < limit; ++i) {
            unsigned id = b.ranked[i];
            auto v = b.labels[id / 2];
            auto &cell = table[pos(v)];
            require(!cell.id[id % 2] && v, "duplicate");
            cell.sig = v;
            cell.id[id % 2] = i + 1;
        }
    }
    unsigned find(Bits v, unsigned sign) const {
        auto &cell = table[pos(v)];
        return cell.sig == v ? cell.id[sign] : 0;
    }
};

} // namespace
