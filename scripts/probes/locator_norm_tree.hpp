// Shared dyadic occupancy enumeration for signed locator modes.
#pragma once
#include <algorithm>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

namespace locator {
using Count = std::uint64_t;
using Signature = std::vector<int>;
using Palette = std::map<Signature, unsigned>;

struct Occupancy {
    Count present;
    Count doubled;
    int size;
};

class NormTree {
    int order_, size_, step_;
    std::map<std::pair<int, Signature>, std::vector<Occupancy>> cache_;

    const std::vector<Occupancy>& visit(int node, const Signature& signature) {
        auto [entry, inserted] = cache_.try_emplace({node, signature});
        auto& out = entry->second;
        if (!inserted) return out;
        const int maximum = node % step_ ? std::min(2, *std::min_element(signature.begin(), signature.end())) : 0;
        const Count bit = Count{1} << (node - 1);
        for (int used = 0; used <= maximum; ++used) {
            const Occupancy current{used ? bit : 0, used == 2 ? bit : 0, used};
            if (signature.size() == 1) {
                if (signature.front() == used) out.push_back(current);
                continue;
            }
            const auto middle = signature.begin() + signature.size() / 2;
            Signature left(signature.begin(), middle), right(middle, signature.end());
            for (auto& x : left) x -= used;
            for (auto& x : right) x -= used;
            const auto& lhs = visit(node / 2, left);
            const auto& rhs = visit((order_ - node) / 2, right);
            for (const auto& a : lhs) {
                for (const auto& b : rhs) {
                    const int weight = used + a.size + b.size;
                    if (weight > size_ || (node == order_ / 4 && weight != size_)) continue;
                    out.push_back({current.present | a.present | b.present,
                                   current.doubled | a.doubled | b.doubled, weight});
                }
            }
        }
        return out;
    }

public:
    NormTree(int order, int size, int step) : order_(order), size_(size), step_(step) {}
    const std::vector<Occupancy>& choices(const Signature& signature) {
        return visit(order_ / 4, signature);
    }
};

} // namespace locator
