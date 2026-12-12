// Enumerate selected supports at six anchors. The Python verifier supplies
// the population of every mode independently of this enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint64_t;
constexpr int order = 64, size = 17, product = 29;
constexpr std::array<int, 6> anchors{0, 16, 32, 48, 1, 33};
std::array<Word, order> digits{};
std::array<bool, order> blocked{};

void make_digits(int j, int lo, int n) {
    for (int k = lo; k < lo+n; ++k) digits[j] |= Word{1} << (4*k);
    digits[order-j] = digits[j];
    if (n > 1) {
        make_digits(j/2, lo, n/2);
        make_digits((order-j)/2, lo+n/2, n/2);
    }
}

struct Mode {
    int a, exponent;
    Word key, expected;
};

// A small negative filter. Every positive result is checked on the entire key.
struct Palette {
    std::array<unsigned char, 65536> filter{};
    std::map<Word, unsigned> signs;
    static unsigned hash(Word x) { return (x * 0x9e3779b97f4a7c15ULL) >> 48; }

    void add(Word key, unsigned bit) {
        if (signs[key] & bit) throw std::invalid_argument("duplicate signed mode");
        signs[key] |= bit;
        filter[hash(key)] |= bit;
    }
    bool contains(Word key, unsigned bit) const {
        if (!(filter[hash(key)] & bit)) return false;
        auto it = signs.find(key);
        return it != signs.end() && (it->second & bit);
    }
};

std::array<Palette, 6> palettes;
std::array<std::array<Word, 6>, 6> pairs{};
std::array<Word, 6> later{};

struct Part {
    Word mask{};
    std::array<Word, 6> keys{};
    int count{}, sum{};
};

using Parts = std::vector<Part>;
using Bins = std::array<std::array<Parts, 128>, size+1>;

class Enumerator {
    int base;
    std::array<Part, order> single{};
    std::map<std::pair<int,Word>, Parts> cache;
    std::map<std::pair<int,Word>, Bins> bins;

    Part combine(const Part& x, const Part& y) const {
        Part r;
        r.mask = x.mask | y.mask;
        r.count = x.count+y.count;
        r.sum = (x.sum+y.sum)%128;
        for (int j = 0; j < 6; ++j) r.keys[j] = x.keys[j]+y.keys[j];
        return r;
    }

    Parts at_node(int i) const {
        Parts out(1);
        for (int j : {i, order-i}) {
            if (blocked[(j+anchors[base])%order]) continue;
            int n = int(out.size());
            for (int t = 0; t < n; ++t) out.push_back(combine(out[t], single[j]));
        }
        return out;
    }

    static bool fits(Word v, Word mask, int count) {
        for (; mask; mask &= mask-1)
            if (int((v >> std::countr_zero(mask)) & 15) < count) return false;
        return true;
    }

    // Each digit records an occupancy sum on a single root-to-leaf path.
    // At most five nodes with two choices each contribute, so digits never carry.
    const Parts& subtree(int i, Word v) {
        auto [it, fresh] = cache.try_emplace({i,v});
        auto& out = it->second;
        if (!fresh) return out;
        for (const auto& local : at_node(i)) {
            if (!fits(v, digits[i], local.count)) continue;
            Word rest = v-local.count*digits[i];
            if (i%2) {
                if (rest == 0) out.push_back(local);
                continue;
            }
            int l = i/2, r = (order-i)/2;
            const auto& left = subtree(l, rest & (15*digits[l]));
            const auto& right = subtree(r, rest & (15*digits[r]));
            for (const auto& x : left) for (const auto& y : right)
                if (local.count+x.count+y.count <= size)
                    out.push_back(combine(local,combine(x,y)));
        }
        return out;
    }

    const Bins& index(int i, Word v) {
        auto [it,fresh] = bins.try_emplace({i,v});
        if (fresh)
            for (const auto& x : subtree(i,v)) it->second[x.count][x.sum].push_back(x);
        return it->second;
    }

public:
    explicit Enumerator(int a) : base(a) {
        for (int i = 0; i < order; ++i) {
            Part& r = single[i];
            r.mask = Word{1} << i;
            r.count = 1;
            r.sum = i;
            for (int b = 0; b < 6; ++b)
                r.keys[b] = digits[(i+anchors[base]+order-anchors[b])%order];
        }
    }

    Word visit(const Mode& m) {
        std::array<Word,6> low{};
        std::array<int,6> exponent{};
        for (int b = 0; b < 6; ++b) {
            int shift = (anchors[b]+order-anchors[base])%order;
            low[b] = (Word{1} << shift)-1;
            exponent[b] = (m.exponent+size*128-size*shift)%128;
        }
        Word seen = 0, only = 0;
        for (const auto& root : at_node(16)) {
            if (!fits(m.key,digits[16],root.count)) continue;
            Word rest = m.key-root.count*digits[16];
            const auto& left = subtree(8, rest & (15*digits[8]));
            const auto& right = index(24, rest & (15*digits[24]));
            for (const auto& x : left) {
                auto u = combine(root,x);
                if (u.count > size) continue;
                const auto& candidates = right[size-u.count][(128+m.exponent-u.sum)%128];
                seen += candidates.size();
                for (const auto& y : candidates) {
                    int more = 0;
                    bool earlier = false;
                    for (int b = 0; b < 6; ++b) {
                        if (b == base) continue;
                        Word key = u.keys[b]+y.keys[b];
                        if (!palettes[b].filter[Palette::hash(key)]) continue;
                        int wrap = std::popcount((u.mask | y.mask) & low[b]);
                        unsigned bit = 1u << (((exponent[b]>>6)+wrap)&1);
                        if (palettes[b].contains(key, bit)) {
                            if (b < base) earlier = true;
                            else {
                                ++pairs[base][b];
                                ++more;
                            }
                        }
                    }
                    ++later[more];
                    if (!earlier && more == 0) ++only;
                }
            }
        }
        if (seen != m.expected) throw std::logic_error("signed population mismatch");
        return only;
    }
};
} // namespace

int main() {
    make_digits(16,0,16);
    for (int a : anchors) blocked[a] = true;
    std::vector<Mode> modes;
    int anchor, exponent;
    Word expected;
    while (std::cin >> anchor) {
        int a = int(std::find(anchors.begin(),anchors.end(),anchor)-anchors.begin());
        if (!(std::cin >> exponent >> expected) || a == 6 || exponent < 0 || exponent >= 128 ||
            (exponent+size*anchor)%64 != product) throw std::invalid_argument("bad mode");
        Word key = 0;
        for (int j = 0, v; j < 16; ++j) {
            if (!(std::cin >> v) || v < 0 || v > 10) throw std::invalid_argument("bad signature");
            key |= Word(v) << (4*j);
        }
        palettes[a].add(key,1u << (exponent/64));
        modes.push_back({a,exponent,key,expected});
    }
    if (!std::cin.eof() || modes.empty()) throw std::invalid_argument("incomplete input");
    Word minimum = modes.front().expected;
    for (int a = 0; a < 6; ++a) {
        Enumerator counter(a);
        for (const auto& mode : modes) if (mode.a == a)
            minimum = std::min(minimum, counter.visit(mode));
        for (int b = a+1; b < 6; ++b)
            std::cout << anchors[a] << ' ' << anchors[b] << ' ' << pairs[a][b] << '\n';
        std::cout.flush();
    }
    for (Word n : later) std::cout << n << '\n';
    std::cout << minimum << '\n';
}
