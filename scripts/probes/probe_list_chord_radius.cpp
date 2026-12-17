// Integer enumeration for probe_list_bls_chords.py --wide.
// The Python front end computes and verifies all input bounds.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
using Int = std::int64_t;
using Wide = __uint128_t;
constexpr int n = 64;
constexpr Int unit = Int(1) << 24;
Int coeff[n][n], diag[n], bound[n];
std::uint64_t visits = 0;

void require(bool ok) {
    if (!ok) {
        std::cerr << "Invalid input or possible nonzero relation\n";
        std::exit(1);
    }
}

void search(int i, Int left, const Int* sums, Int error) {
    ++visits;
    if (i < 0) {
        require(error == 0);
        return;
    }
    // The two sequences start at floor(-delta/unit) and its successor.
    // Absolute distance from the centre is nondecreasing in each sequence.
    const Int delta = sums[i];
    const Int start = -delta / unit - ((-delta % unit) < 0);
    for (Int step : {-1, 1}) {
        const Int initial = step > 0 ? std::max(-bound[i],start+1) : std::min(bound[i],start);
        for (Int x = initial; std::abs(x) <= bound[i]; x += step) {
            const Int q = std::max<Int>(0, std::abs(delta + x * unit) - error);
            if (q >= 16*unit) break;  // d >= 2, radius <= 400
            const Int cost = (Wide(q)*q*diag[i]) >> 56;
            if (cost > left) break;
            if (error == 0 && x < 0) break;
            if (!x) {
                search(i-1, left-cost, sums, error);
            } else {
                Int next[n];
                for (int j = 0; j < i; ++j)
                    next[j] = sums[j] + x*coeff[i][j];
                search(i-1, left-cost, next, error+std::abs(x));
            }
        }
    }
}
}  // namespace

int main() {
    Int radius;
    std::cin >> radius;
    require(std::cin.good() && radius > 0 && radius <= 400);
    Int total = 0;
    for (int i = 0; i < n; ++i) {
        std::cin >> diag[i] >> bound[i];
        require(std::cin.good() && diag[i] >= 2*unit && diag[i] < 1024*unit);
        require(bound[i] >= 0 && bound[i] < (Int(1)<<30));
        total += bound[i];
        for (int j = 0; j < i; ++j) {
            std::cin >> coeff[i][j];
            require(std::cin.good() && -unit <= coeff[i][j] && coeff[i][j] <= unit);
        }
    }
    require(total < (Int(1)<<30));
    Int sums[n]{};
    search(n-1, radius << 16, sums, 0);
    std::cout << "Excluded nonzero vectors through squared radius " << radius
              << " in " << visits << " enumeration nodes\n";
}
