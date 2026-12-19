// SPDX-License-Identifier: MIT OR Apache-2.0
// Simultaneous fourth- and eighth-root classes for the named list witness.
// All nodes through level five have even exponent, so a tree fits in 128 bits.
// Build with a C++17 compiler supporting unsigned __int128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
using Mask = unsigned __int128;
using Count = std::int64_t;
constexpr int H = 1 << 22;
constexpr int target = 20;

void check(bool ok, const char *what) {
    if (!ok)
        throw std::runtime_error(what);
}

Mask node(int j) {
    check(!(j & 1), "odd internal exponent");
    return Mask(1) << ((j & 255) >> 1);
}

int count(Mask a) {
    return __builtin_popcountll(a) + __builtin_popcountll(a >> 64);
}

int smallest(Mask a) {
    auto l = std::uint64_t(a);
    return 2 * (l ? __builtin_ctzll(l) : 64 + __builtin_ctzll(a >> 64));
}

template <class F> void subsets(Mask s, F f) {
    Mask t = s;
    for (;;) {
        f(t);
        if (!t)
            break;
        t = (t - 1) & s;
    }
}

template <class F> Mask image(Mask a, F f) {
    Mask out = 0;
    for (; a; a &= a - 1)
        out |= f(smallest(a));
    return out;
}

Mask reflect(Mask a, int t) {
    return image(a, [=](int j) { return node(t - j); });
}

Mask descend(Mask a) {
    return image(a, [](int j) { return node(128 - j / 2) | node(256 - j / 2); });
}

// Each local row remembers the trees needed for the exact intersection
// only when the deepest split set is invariant under translation by 128.
struct Summary {
    int key, cost, pole;
    bool operator<(const Summary &b) const {
        return std::tie(key, cost, pole) < std::tie(b.key, b.cost, b.pole);
    }
};
struct Mass {
    Count n = 0;
    std::vector<Mask> symmetric;
};
struct Row {
    Summary s;
    Mass mass;
};
struct Group {
    Mask label;
    std::vector<Row> rows;
};
using Groups = std::vector<Group>;
using Partial = std::map<Mask, std::map<Summary, Mass>>;

Mask layer(int a) {
    Mask s = 0;
    for (int j = 0; j < 4; ++j)
        s |= node(a + 64 * j) | node(-a + 64 * j);
    return s;
}

int oppositeCost(Mask selected) {
    int c = 0;
    for (int j = 2; j < 64; j += 2) {
        int n = count(selected & (node(j) | node(-j)));
        int m = count(selected & (node(128 + j) | node(128 - j)));
        c += std::abs(n - m);
    }
    return std::min(7, c);
}

int phase(Mask a) {
    int x = 0;
    for (; a; a &= a - 1)
        x += smallest(a);
    return x & 255;
}

// t = -r. A split at j contributes j to the removed expansion phase.
// On the right we store the complement of every additive key.
struct Product {
    int power = 0;
    std::array<int, 16> exponent{};
    void factor(int j, int m) {
        j &= 255;
        if ((j & 7) == 0) {
            check((j & 31) != 0, "level of factored node");
            factor(j / 2, m);
            factor(j / 2 + 128, m);
            return;
        }
        check((j & 7) == 4, "level of factor");
        if (j > 128) {
            power += m * (128 + j);
            j = 256 - j;
        }
        exponent[j / 8] += m;
    }
    Mask encode() const {
        Mask key = power & 255;
        for (int a : exponent) {
            check(-16 <= a && a < 16, "exponent overflow");
            key = (key << 6) | (a + 32);
        }
        return key;
    }
};

const Mask baseline = Product().encode();
Mask label(Mask up, Mask down, int t) {
    Product p;
    for (Mask a = up; a; a &= a - 1) {
        int j = smallest(a);
        p.factor(j + t, 1);
        p.factor(2 * t - j, -1);
    }
    for (Mask a = down; a; a &= a - 1) {
        int j = smallest(a);
        p.factor(j + t, -1);
        p.factor(2 * t - j, 1);
    }
    return p.encode();
}
// Each local signed coordinate is in [-16,15]. Subtracting the bias once
// leaves all combined six-bit digits in range. Drop a phase carry modulo 256.
Mask join(Mask l, Mask r) {
    return (l + r - baseline) & ((Mask(1) << 104) - 1);
}

Groups components(bool eighth, bool left) {
    int t = eighth ? 224 : 64;
    Mask S = layer(left ? 8 : 24);
    Mask J = image(S, [](int j) { return node(-2 * j); });
    Mask U = descend(S), V = descend(U);
    check(count(S) == 8 && count(U) == 16 && count(V) == 32 && count(J) == 4, "layers");
    check(reflect(S, t) == (eighth ? layer(left ? 24 : 8) : S), "level three mates");
    check(reflect(U, t) == U && reflect(V, t) == V, "later mates");
    Partial data;
    subsets(J, [&](Mask missing) {
        Mask a3 = S & ~descend(missing);
        subsets(a3, [&](Mask s3) {
            Mask a4 = descend(s3);
            subsets(a4, [&](Mask s4) {
                int size = count(s3) + count(s4) - count(missing);
                if (size > target + 4)
                    return;
                Mask lab = label(missing, s3 | s4, t);
                Mask a5 = descend(s4);
                Mask eligible = a5 & reflect(a5, t);
                Mask representatives =
                    image(eligible, [=](int j) { return j < ((t - j) & 255) ? node(j) : Mask(0); });
                int initial = phase(s3 | s4) - phase(missing);
                Mask upper = missing | (a3 & ~s3) | (a4 & ~s4);
                auto &labels = data[lab];
                subsets(representatives, [&](Mask one) {
                    int num = size + 2 * count(one);
                    if (num > target + 4)
                        return;
                    Mask s5 = one | reflect(one, t);
                    Mask selected = upper | (a5 & ~s5);
                    int C = oppositeCost(selected);
                    int c =
                        count(selected & ~reflect(selected, 0)) + 2 * count(s5 & ~reflect(s5, 0));
                    int ph = (initial + count(one) * t) & 255;
                    int k = left ? num : target - num;
                    int q = left ? ph : (-ph) & 255;
                    int key = (k + 4) * 256 + q;
                    auto &row = labels[{key, C, std::min(17, c)}];
                    ++row.n;
                    if (std::uint64_t(s5) == std::uint64_t(s5 >> 64))
                        row.symmetric.push_back(missing | s3 | s4 | s5);
                });
            });
        });
    });
    Groups groups;
    for (auto &g : data) {
        groups.push_back({g.first, {}});
        for (auto &row : g.second)
            groups.back().rows.push_back({row.first, std::move(row.second)});
    }
    return groups;
}

bool allowed(const Row &x, const Row &y) {
    return x.s.cost + y.s.cost >= 7 && x.s.pole + y.s.pole >= 17;
}

struct Right {
    int id;
    const Row *row;
};
template <class F> void joins(const Groups &left, const Groups &right, F process) {
    std::vector<std::vector<Right>> index(29 * 256);
    for (int i = 0; i < int(right.size()); i++)
        for (const auto &y : right[i].rows)
            index.at(y.s.key).push_back({i, &y});
    std::vector<Count> acc(right.size());
    std::vector<int> used;
    for (int i = 0; i < int(left.size()); ++i) {
        auto &l = left[i];
        for (const auto &x : l.rows) {
            for (auto z : index.at(x.s.key)) {
                const Row &y = *z.row;
                if (!allowed(x, y))
                    continue;
                if (!acc[z.id])
                    used.push_back(z.id);
                acc[z.id] += x.mass.n * y.mass.n;
            }
        }
        for (int k : used) {
            process(join(l.label, right[k].label), i, k, acc[k]);
            acc[k] = 0;
        }
        used.clear();
    }
}
constexpr int gains[] = {13, 14, 15, 42, 43, 44, 45, 46};
constexpr int nGains = 8;
using Totals = std::array<Count, nGains>;

struct Shared {
    std::vector<Mask> signatures;
    Totals exclusive{}, raw{};
};

// Exponents 0, 32 and 64 never occur in a signature. Use their bits for the
// largest gain at which this class was selected, then mask them for sorting.
const Mask spare = node(0) | node(32) | node(64);
Mask tag(int g) {
    return (g & 1) * node(0) | ((g >> 1) & 1) * node(32) | ((g >> 2) & 1) * node(64);
}
int decode(Mask x) {
    return int(x & 1) + 2 * int((x >> 16) & 1) + 4 * int((x >> 32) & 1);
}

struct Table {
    Groups left, right;
    std::vector<Mask> keys;
};

constexpr int nTop = H / gains[0];
constexpr Mask bottom = (Mask(1) << 24) - 1;
void rank(Table &tab, bool eighth) {
    tab.left = components(eighth, true);
    tab.right = components(eighth, false);
    std::cout << "components " << tab.left.size() << " " << tab.right.size() << std::endl;
    // A record uses 104 key bits and 24 checked population bits.
    std::vector<Mask> raw;
    raw.reserve(eighth ? 70000000 : 48000000);
    joins(tab.left, tab.right, [&](Mask key, int, int, Count n) {
        check(n > 0 && Mask(n) <= bottom, "packing a mass");
        raw.push_back((key << 24) | Mask(n));
    });
    std::sort(raw.begin(), raw.end());
    int last = 0;
    for (int i = 0; i < int(raw.size());) {
        Mask key = raw[i] >> 24;
        Count n = 0;
        do {
            n += Count(raw[i++] & bottom);
        } while (i < int(raw.size()) && (raw[i] >> 24) == key);
        check(n > 0 && Mask(n) <= bottom, "packing a sum");
        // Descending mass, then ascending key.
        raw[last++] = ((bottom - Mask(n)) << 104) | key;
    }
    std::cout << "pairs " << raw.size() << " classes " << last << std::endl;
    raw.resize(last);
    check(last >= nTop, "too few classes");
    std::nth_element(raw.begin(), raw.begin() + nTop, raw.end());
    raw.resize(nTop);
    std::sort(raw.begin(), raw.end());
    tab.keys = raw;
}

Count weight(Mask v) {
    return Count(bottom - (v >> 104));
}
Mask bin(Mask v) {
    return v & ((Mask(1) << 104) - 1);
}

struct KeyIndex {
    static constexpr int size = 1 << 20;
    std::vector<int> table;
    std::vector<Mask> keys;
    int lookup(Mask key) const {
        auto x = std::uint64_t(key) ^ std::uint64_t(key >> 64);
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        int h = int((x ^ (x >> 31)) & (size - 1));
        while (table[h] != -1 && bin(keys[table[h]]) != key)
            h = (h + 1) & (size - 1);
        return h;
    }
    explicit KeyIndex(const std::vector<Mask> &v) : table(size, -1), keys(v) {
        check(v.size() < size / 2, "table full");
        for (int i = 0; i < int(v.size()); ++i) {
            int pos = lookup(bin(v[i]));
            check(table[pos] == -1, "repeated key");
            table[pos] = i;
        }
    }
};

using Quotas = std::array<std::array<int, 6>, nGains>;
Quotas allocate(const Table &fourth, const Table &eighth) {
    Quotas out{};
    for (int g = 0; g < nGains; ++g) {
        int k = H / gains[g];
        auto &row = out[g];
        for (int j = 0; j < 5 * k; ++j) {
            int best = -1;
            Count top = 0;
            for (int i = 0; i < 6; ++i) {
                if (row[i] == k)
                    continue;
                Count n = weight((i < 2 ? fourth : eighth).keys[row[i]]);
                if (n > top) {
                    best = i;
                    top = n;
                }
            }
            check(best >= 0, "no quota");
            ++row[best];
        }
        std::cout << "quota " << gains[g];
        for (int i = 0; i < 6; ++i) {
            std::cout << " " << row[i];
            check(!g || row[i] <= out[g - 1][i], "quotas not nested");
        }
        std::cout << std::endl;
    }
    return out;
}

void append(Shared &out, bool eighth, const Table &tab, const Quotas &quota) {
    KeyIndex index(tab.keys);
    // Reconstruct the selected classes independently of the sorted populations.
    std::vector<Count> replay(nTop);
    joins(tab.left, tab.right, [&](Mask key, int a, int b, Count n) {
        int rank = index.table[index.lookup(key)];
        if (rank < 0)
            return;
        std::vector<Mask> trees;
        Count total = 0;
        const auto &side = tab.right[b].rows;
        for (const auto &x : tab.left[a].rows) {
            auto start = std::lower_bound(side.begin(), side.end(), x.s.key,
                                          [](const Row &r, int k) { return r.s.key < k; });
            for (auto it = start; it != side.end() && it->s.key == x.s.key; ++it) {
                const auto &y = *it;
                if (!allowed(x, y))
                    continue;
                total += x.mass.n * y.mass.n;
                for (Mask m : x.mass.symmetric)
                    for (Mask v : y.mass.symmetric)
                        trees.push_back(m | v);
            }
        }
        check(total == n && Count(trees.size()) <= n, "pair replay");
        replay[rank] += total;
        for (int i = (eighth ? 2 : 0); i < (eighth ? 6 : 2); ++i) {
            int u = 2 * (i - (eighth ? 2 : 0)) + 1;
            int last = -1;
            for (int g = 0; g < nGains; ++g) {
                if (rank >= quota[g][i])
                    break;
                last = g;
                out.exclusive[g] += n - Count(trees.size());
                out.raw[g] += n;
            }
            if (last < 0)
                continue;
            for (auto tree : trees) {
                Mask transformed = image(tree, [=](int x) { return node(x * u); });
                check(!(transformed & spare), "reserved node");
                out.signatures.push_back(transformed | tag(last));
            }
        }
    });
    for (int i = 0; i < nTop; ++i)
        check(replay[i] == weight(tab.keys[i]), "class replay");
    std::cout << "replayed " << nTop << " classes, maximum " << replay.front() << std::endl;
}
void report(Shared &data) {
    auto &sig = data.signatures;
    std::sort(sig.begin(), sig.end(), [](Mask x, Mask y) { return (x & ~spare) < (y & ~spare); });
    Totals distinct{};
    for (std::size_t i = 0; i < sig.size();) {
        auto key = sig[i] & ~spare;
        int last = -1;
        std::size_t n = i;
        do {
            last = std::max(last, decode(sig[i++]));
        } while (i < sig.size() && (sig[i] & ~spare) == key);
        check(i - n <= 6, "more copies than orientations");
        for (int g = 0; g <= last; ++g)
            ++distinct[g];
    }
    for (int g = 0; g < nGains; ++g) {
        Count total = distinct[g] + data.exclusive[g];
        constexpr Totals expected = {276103150, 263840009, 252790011, 129799905,
                                     127754004, 125774088, 123879644, 122058811};
        check(total == expected[g], "unexpected union size");
        check(total <= data.raw[g], "overlap count");
        std::cout << "gain " << gains[g] << " raw " << data.raw[g] << " exclusive "
                  << data.exclusive[g] << " distinct-symmetric " << distinct[g] << " overlap "
                  << data.raw[g] - total << " total " << total << std::endl;
    }
}
} // namespace

int main(int argc, char **) {
    if (argc != 1) {
        std::cerr << "usage: probe_eighth_root_classes\n";
        return 2;
    }
    try {
        Table fourth, eighth;
        rank(fourth, false);
        rank(eighth, true);
        auto quota = allocate(fourth, eighth);
        Shared data;
        append(data, false, fourth, quota);
        append(data, true, eighth, quota);
        report(data);
    } catch (const std::exception &e) {
        std::cerr << "census failed: " << e.what() << "\n";
        return 1;
    }
}
