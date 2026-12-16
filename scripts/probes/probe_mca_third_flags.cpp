// Paired third-order contact weights. See mca-third-flags.md.
// Each input line m W V prints t, C_t and R_t for t=0,...,V.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "This certificate requires assertions"
#endif

using Int = std::int64_t;

static void profile(int m, int w, int v) {
    assert(0 < m && m <= 6000 && 0 <= w && w <= 6000 && 0 <= v && v <= 20000);
    std::vector<Int> count(v+2), intercept(v+2), slope(v+2);
    const auto add = [&](int l, int r, int a, int b) {
        if (r < l) return;
        assert(0 <= l && r <= v);
        intercept[l] += a;
        intercept[r+1] -= a;
        slope[l] += b;
        slope[r+1] -= b;
    };
    for (int k = 0; 3*k <= w; ++k) {
        for (int j = 0; 2*j+3*k <= w; ++j) {
            for (int i = 0; i+2*j+3*k <= w; ++i) {
                const int n = i+j+k;
                if (n > v) break;
                const int h = w-i-2*j-3*k;
                const int g = std::min({3*h, h+i+j, (6*h+3*i)/4});
                const int cut = (g+2)/3;
                ++count[n];
                // For s=t-n below cut, the summand is max(0,m-4s).
                // From cut onward it is max(0,m-s-g).
                add(n, std::min({v, n+cut-1, n+(m-1)/4}), m+4*n, -4);
                add(n+cut, std::min(v, n+m-g-1), m+n-g, -1);
            }
        }
    }
    Int cols = 0, a = 0, b = 0;
    for (int t = 0; t <= v; ++t) {
        cols += count[t];
        a += intercept[t];
        b += slope[t];
        const Int rank = a+b*t;
        assert(0 <= rank && rank <= m*cols);
        std::cout << t << ' ' << cols << ' ' << rank << '\n';
    }
}

int main(int argc, char **argv) {
    (void)argv;
    int m, w, v;
    if (argc != 1) {
        std::cerr << "usage: probe_mca_third_flags (no arguments) with stdin lines 'm W V' (1 <= m <= 6000, 0 <= W <= 6000, 0 <= V <= 20000)\n";
        return 2;
    }
    while (std::cin >> m >> w >> v) {
        if (m < 1 || m > 6000 || w < 0 || w > 6000 || v < 0 || v > 20000) {
            std::cerr << "usage: probe_mca_third_flags with stdin lines 'm W V' (1 <= m <= 6000, 0 <= W <= 6000, 0 <= V <= 20000)\n";
            return 2;
        }
        profile(m, w, v);
    }
}
