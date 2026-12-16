// Local third-order rank bounds. See mca-third-quotient.md.
// Report one layer at a time. Weighted summation takes place in Python.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "This certificate requires assertions"
#endif

using Int = std::int64_t;

// Three variables, degree t, index strictly below e.
static Int two(int t, int e) {
    if (e <= 0) return 0;
    if (e <= t+1) return Int(e+1)*(e+1)/4;
    Int all = Int(t+1)*(t+2)/2;
    if (e > 2*t) return all;
    return all - Int(2*t-e+2)*(2*t-e+2)/4;
}

// A certified subspace of the second-order kernel, with no last exponent cap.
static Int slice(int t, int lo, int w, int order) {
    t = std::min(t, w);
    lo = std::max(lo, 0);
    order = std::max(order, 0);
    if (lo > w || order > w || lo > 2*t || order > 2*t) return 0;
    const int i = std::max({0, 2*lo+order-2*w, (2*lo+order-2*t+2)/3});
    const int j = std::max(0, lo+2*order-2*w);
    t -= i+2*j;
    w -= 2*(i+j);
    if (w < 0 || t < 0) return 0;
    t = std::min(t, w);
    return std::max(Int(0), two(t,w+1)-two(t,lo-2*i-j)-two(t,order-i-2*j));
}

// Coefficients of the reciprocal Gaussian-binomial denominator, cumulated.
static void profile(int m, int w, int v) {
    assert(0 < m && m <= 6000 && 0 < w && w <= 6000 && 0 <= v && v <= 20000);
    std::vector<Int> c(m+w+2);
    c[1] = 1;
    for (int d : {1, 1, 2, 3}) {
        for (int j = d+1; j < int(c.size()); ++j) c[j] += c[j-d];
    }
    const auto at = [&](int j) { return j <= 0 ? Int(0) : c[j]; };
    const auto three = [&](int t, int j) {
        assert(j < int(c.size()));
        return at(j) - at(j-t-1) - at(j-t-2) - at(j-t-3)
            + at(j-2*t-3) + at(j-2*t-4) + at(j-2*t-5) - at(j-3*t-6);
    };
    for (int t = 0; t <= v; ++t) {
        Int total = 0;
        const Int count = three(t, w+1);
        for (int y = t-m+1; y <= w; ++y) {
            const int order = m+y-t;
            const Int cols = count-three(t, y);
            const Int rows = three(t, order)-three(t, y-t);
            // For 2j >= order the entire slice vanishes. Sum this tail at once.
            const int tail = (order+1)/2;
            Int free = 0;
            if (tail <= t && 3*tail <= w)
                free = three(t-tail,w+1-3*tail)-three(t-tail,y-3*tail);
            const int last = std::min({t,w/3,tail-1,w-order});
            for (int j = 0; j <= last; ++j)
                free += slice(t-j, y-3*j, w-3*j, order-2*j);
            assert(0 <= free && free <= cols && 0 <= rows);
            total += std::min(cols-free, rows);
        }
        assert(0 <= total && total <= Int(m+w)*count);
        std::cout << t << ' ' << count << ' ' << total << '\n';
    }
    std::cout.flush();
}

int main(int argc, char **argv) {
    (void)argv;
    int m, w, v;
    if (argc != 1) {
        std::cerr << "usage: probe_mca_third_rank (no arguments) with stdin lines 'm W V' (1 <= m <= 6000, 1 <= W <= 6000, 0 <= V <= 20000)\n";
        return 2;
    }
    while (std::cin >> m >> w >> v) {
        if (m < 1 || m > 6000 || w < 1 || w > 6000 || v < 0 || v > 20000) {
            std::cerr << "usage: probe_mca_third_rank with stdin lines 'm W V' (1 <= m <= 6000, 1 <= W <= 6000, 0 <= V <= 20000)\n";
            return 2;
        }
        profile(m, w, v);
    }
}
