// Integer triangular enumeration for the BLS pole derivative certificate.
// Input is generated and checked by pole_derivative.py.
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
using Z = std::int64_t;
constexpr int rank = 64;
constexpr Z entry_limit = Z{1} << 30;
constexpr Z coefficient_limit = 1000000;
constexpr Z radius_squared = Z{128} << 48;
Z upper[rank][rank], x[rank];
std::uint64_t nodes = 0;

void require(bool ok) {
    if (!ok) {
        std::cerr << "Invalid certificate, bound violation or short vector\n";
        std::exit(1);
    }
}

void enumerate(int row, Z remaining, bool zero_suffix) {
    ++nodes;
    if (row < 0) {
        require(zero_suffix);
        return;
    }
    // Every summand is less than 2^50 in magnitude, with fewer than 64 terms.
    Z offset = 0;
    for (int j = row + 1; j < rank; ++j) {
        offset += upper[row][j] * x[j];
    }
    const Z step = upper[row][row];
    const Z start = -offset / step;  // truncation toward zero
    const auto visit = [&](Z candidate) {
        require(-coefficient_limit <= candidate && candidate <= coefficient_limit);
        const Z y = offset + candidate * step;
        if (y < -2000000000 || y > 2000000000 || y * y > remaining) {
            return false;
        }
        x[row] = candidate;
        enumerate(row - 1, remaining - y * y, zero_suffix && candidate == 0);
        return true;
    };
    visit(start);
    // Each ray is monotone starting one step from start. Test both rays
    // even if start itself fails. With zero suffix, use sign symmetry.
    for (Z b = start + 1; visit(b); ++b) {}
    if (!zero_suffix) {
        for (Z b = start - 1; visit(b); --b) {}
    }
}
}  // namespace

int main() {
    for (int i = 0; i < rank; ++i) {
        for (int j = 0; j < rank; ++j) {
            auto& v = upper[i][j];
            require(bool(std::cin >> v));
            require(-entry_limit < v && v < entry_limit);
            require(j >= i || v == 0);
        }
        require(upper[i][i] > 0);
    }
    std::cin >> std::ws;
    require(std::cin.eof());
    enumerate(rank - 1, radius_squared, true);
    std::cout << nodes << '\n';
}
