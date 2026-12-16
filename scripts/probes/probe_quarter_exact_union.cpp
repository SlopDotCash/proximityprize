// Count multiplicity-three and multiplicity-four supports by opposite anchor pairs.
#include "locator_norm_tree.hpp"
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <unordered_map>

namespace {
using locator::Count;
using locator::NormTree;
using locator::Occupancy;
using locator::Signature;
using Palette = std::unordered_map<Count, unsigned>;

struct Half {
    Count mask;
    int sum;
};

struct Totals {
    Count opposite{}, third{}, fourth{};
};

class Census {
    int order, size, step, product;
    std::array<Count, 64> digit{};
    std::array<Palette, 4> palette;
    std::array<std::map<Signature, unsigned>, 4> modes;
    NormTree tree;

    // The order is at most 64 and the root node is reserved. At most
    // four nodes per path can each contribute two, so base 16 is exact.
    void fill(int node, int start, int length) {
        for (int j = start; j < start + length; ++j) {
            digit[node] |= Count{1} << (4*j);
        }
        digit[order-node] = digit[node];
        if (length > 1) {
            fill(node/2, start, length/2);
            fill((order-node)/2, start+length/2, length/2);
        }
    }

    int residue(int a) const {
        return (product+order-size*step*a%order)%order;
    }

    bool accepted(int a, Count key, int sum) const {
        auto it = palette[a].find(key);
        int e = sum%(2*order);
        return it != palette[a].end() && e%order == residue(a) && (it->second & (1u << (e/order)));
    }

    bool adjacent(int base, Count roots, int shift) const {
        Count key = 0;
        int sum = 0;
        while (roots) {
            int j = (std::countr_zero(roots)+order-shift*step)%order;
            key += digit[j];
            sum += j;
            roots &= roots-1;
        }
        return accepted((base+shift)%4, key, sum);
    }

    std::vector<Half> choices(Count singles) const {
        std::vector<Half> out{{0,0}};
        out.reserve(Count{1} << std::popcount(singles));
        while (singles) {
            int j = std::countr_zero(singles);
            auto n = out.size();
            for (std::size_t u = 0; u < n; ++u) {
                auto [mask, sum] = out[u];
                out[u] = {mask | (Count{1} << j), sum+j};
                out.push_back({mask | (Count{1} << (order-j)), sum+order-j});
            }
            singles &= singles-1;
        }
        return out;
    }

    void visit(int a, unsigned signs, const Occupancy& occ, Totals& total) const {
        Count opp = 0, fixed = 0;
        int fixed_sum = 0;
        for (Count bits = occ.present; bits; bits &= bits-1) {
            int j = std::countr_zero(bits)+1;
            opp += digit[order/2-j];
            if ((occ.doubled >> (j-1)) & 1) {
                opp += digit[order/2-j];
                fixed |= (Count{1} << j) | (Count{1} << (order-j));
                fixed_sum += order;
            }
        }
        auto found = palette[a+2].find(opp);
        if (found == palette[a+2].end()) return;
        Count right = (occ.present ^ occ.doubled) << 1, left = 0;
        int half = std::popcount(right)/2;
        for (int i = 0; i < half; ++i) {
            left |= right & -right;
            right &= right-1;
        }
        // Index the first half by its contribution to the product exponent.
        auto lhs = choices(left);
        std::vector<int> next(lhs.size());
        std::array<int,64> head;
        head.fill(-1);
        for (int i = 0; i < int(lhs.size()); ++i) {
            int e = lhs[i].sum%order;
            next[i] = head[e];
            head[e] = i;
        }
        for (auto [mask, sum] : choices(right)) {
            int need = (residue(a)+order-sum%order)%order;
            for (int i = head[need]; i >= 0; i = next[i]) {
                int e = (fixed_sum+sum+lhs[i].sum)%(2*order);
                if (!(signs & (1u << (e/order)))) continue;
                Count roots = fixed | mask | lhs[i].mask;
                int low = std::popcount(roots & ((Count{1} << (order/2))-1));
                int other = (e+order*(low+2*size)-size*(order/2))%(2*order);
                if (other%order != residue(a+2)) throw std::logic_error("opposite exponent");
                // The shift subtracts size*order/2 and adds order per wrapped label.
                if (!(found->second & (1u << (other/order)))) continue;
                ++total.opposite;
                int more = int(adjacent(a, roots, 1)) + int(adjacent(a, roots, 3));
                if (more == 1) ++total.third;
                if (more == 2) ++total.fourth;
            }
        }
    }

public:
    Census(int n, int k, int p)
        : order(n), size(k), step(n/4), product(p), tree(n,k,n/4) {
        fill(step, 0, step);
    }

    void read() {
        int a, e;
        while (std::cin >> a) {
            if (!(std::cin >> e) || a < 0 || a >= 4 || e < 0 || e >= 2*order ||
                e%order != residue(a)) throw std::invalid_argument("invalid mode");
            Signature s(step);
            Count key = 0;
            for (int i = 0; i < step; ++i) {
                if (!(std::cin >> s[i]) || s[i] < 0 || s[i] > 8)
                    throw std::invalid_argument("invalid leaf");
                key |= Count(s[i]) << (4*i);
            }
            unsigned bit = 1u << (e/order);
            if (palette[a][key] & bit) throw std::invalid_argument("duplicate mode");
            palette[a][key] |= bit;
            modes[a][s] |= bit;
        }
        if (!std::cin.eof()) throw std::invalid_argument("incomplete board");
    }

    Totals count(int a) {
        Totals result;
        for (const auto& [s, signs] : modes[a])
            for (const auto& occ : tree.choices(s)) visit(a, signs, occ, result);
        return result;
    }
};
} // namespace

int main(int argc, char **argv) {
    (void)argv;
    int n, k, p;
    if (argc != 1 || !(std::cin >> n >> k >> p) || n < 8 || n > 64 ||
        !std::has_single_bit(unsigned(n)) || k < 1 || k > n-4 || p < 0 || p >= n) {
        std::cerr << "usage: probe_quarter_exact_union (no arguments) with stdin 'n k p' (n a power of two, 8 <= n <= 64, 1 <= k <= n - 4, 0 <= p < n) then palette rows\n";
        return 2;
    }
    Census census(n,k,p);
    census.read();
    for (int a : {0,1}) {
        const auto counts = census.count(a);
        std::cout << counts.opposite << ' ' << counts.third << ' ' << counts.fourth << '\n';
    }
}
