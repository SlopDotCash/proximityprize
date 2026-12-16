// Integer rank bounds for one homogeneous layer at a time.
// The caller uses arbitrary precision to sum layers and apply scalar weights.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error "Assertions are part of this verifier"
#endif

using Int = std::int64_t;

// Number of b0+b1+b2=t with b1+2*b2 < end and b2 <= cap.
static Int count(Int t, Int end, Int cap) {
    if (t < 0 || end <= 0 || cap < 0) return 0;
    const Int last = std::min({t, cap, (end - 1) / 2});
    const Int split = std::clamp(end - 1 - t, Int(-1), last);
    // Sum min(t-b2+1, end-2*b2), splitting where the two lines cross.
    return (split+1)*(t+1) - split*(split+1)/2
        + (last-split)*end - last*(last+1) + split*(split+1);
}

static Int kernel(Int t, Int lo, Int w, Int cap, Int order) {
    // Remove u, w, v, u-v, or the conic in the notation of mca-prolonged-jets.
    while (true) {
        t = std::min(t, w);
        lo = std::max(Int(0), lo);
        order = std::max(Int(0), order);
        if (t < 0 || cap < 0) return 0;
        const Int b = std::max({2*t-w, t-cap, Int(0)});
        if (lo+b > 2*t || b+order > 2*t) return 0;
        if (order == 0) break;
        if (2*lo+order > 2*t) {
            const Int i = (2*lo+order-2*t+2)/3;
            t -= i; lo -= 2*i; w -= 2*i; cap -= i; order -= i;
        } else if (lo > 2*cap) {
            const Int i = lo-2*cap;
            t -= i; lo -= i; w -= i;
        } else if (order > 2*cap) {
            const Int i = order-2*cap;
            t -= i; w -= i; order -= i;
        } else if (lo+2*b+2*order > 4*t) {
            const Int i = std::min({lo+2*b+2*order-4*t, lo, (order+1)/2});
            assert(i > 0);
            t -= 2*i; lo -= i; w -= 2*i; cap -= i; order -= 2*i;
        } else break;
    }
    return std::max(Int(0), count(t,w+1,cap)-count(t,lo,cap)-count(t,order,t));
}

int main(int argc, char **argv) {
    (void)argv;
    Int m, w, a, v;
    if (argc != 1) {
        std::cerr << "usage: probe_mca_quotient_rank (no arguments) with stdin lines 'm W a V' (1 <= m <= 60000, 0 <= W <= 60000, 0 <= a <= W, 0 <= V <= 60000)\n";
        return 2;
    }
    while (std::cin >> m >> w >> a >> v) {
        if (m < 1 || m > 60000 || w < 0 || w > 60000 || a < 0 || a > w || v < 0 || v > 60000) {
            std::cerr << "usage: probe_mca_quotient_rank with stdin lines 'm W a V' (1 <= m <= 60000, 0 <= W <= 60000, 0 <= a <= W, 0 <= V <= 60000)\n";
            return 2;
        }
        for (Int t = 0; t <= v; ++t) {
            const Int source = count(t, w+1, a);
            Int rank = 0;
            for (Int s = -w; s < m-t; ++s) {
                const Int cols = source - count(t, -s, a);
                const Int rows = count(t, m-t-s, t) - count(t, -t-s, t);
                const Int free = kernel(t, -s, w, a, m-t-s);
                assert(0 <= free && free <= cols && 0 <= rows);
                rank += std::min(cols-free, rows);
            }
            // At most 120000 shifts of rank <= binom(60002,2).
            assert(0 <= rank && rank <= (m+w)*source);
            std::cout << t << ' ' << source << ' ' << rank << '\n';
        }
        std::cout.flush();
    }
}
