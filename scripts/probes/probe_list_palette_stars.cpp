// Affine incidences between reciprocal grids for list-palette-stars.md.
// Compile with c++ -O3 -std=c++17. Uses no floating point arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>

namespace {
using U = std::uint64_t;
constexpr U q = 2013265921;
constexpr unsigned capacity = 1 << 18;
U t[256], inverses[256];
unsigned keys[capacity], counts[capacity];

U power(U x, U n) {
    if (!n) return 1;
    return power(x*x%q,n/2)*(n%2 ? x : 1)%q;
}

// e is the label of the palette centre. Slopes are inverted for convenience.
int cost(int e, int a) {
    std::fill_n(keys,capacity,0);
    int forced = 0;
    if (e == a) ++forced;
    if (e+a == 256) ++forced;
    int entries = 0;
    for (int y = 1; y < 256; ++y) if (y != a) {
        U r = (q+t[y]-t[a])%q;
        for (int x = 1; x < 256; ++x) if (x != e) {
            if ((e == a && x == y) || (e+a == 256 && x+y == 256)) continue;
            unsigned k = r*inverses[x]%q;
            if (!k) std::exit(1);
            unsigned h = (k*2654435761u)>>14;
            while (keys[h] && keys[h] != k) h = (h+1)&(capacity-1);
            if (!keys[h]) { keys[h] = k; counts[h] = 0; }
            if (++counts[h] > 254) std::exit(2);
            ++entries;
        }
    }
    if (entries != 254*(254-forced)) std::exit(3);
    int histogram[255] = {};
    for (unsigned i = 0; i < capacity; ++i) if (keys[i]) ++histogram[counts[i]];
    int degrees = 32*forced, slots = 33-forced;
    for (int j = 254; j > 1; --j) {
        int take = std::min(slots,histogram[j]);
        slots -= take;
        degrees += j*take;
    }
    return (degrees+slots+1)/2;
}
} // namespace

int main() {
    for (U i = 2; i*i <= q; ++i) if (q%i == 0) return 4;
    U z = power(31,(q-1)/256);
    if (power(z,128) != q-1) return 5;
    for (int i = 1; i < 256; ++i) t[i] = power((q+1-power(z,i))%q,q-2);
    for (int e = 1; e <= 128; e *= 2) {
        for (int x = 1; x < 256; ++x) inverses[x] = power((q+t[x]-t[e])%q,q-2);
        std::array<int,255> scores{};
        for (int a = 1; a < 256; ++a) scores[a-1] = cost(e,a);
        std::sort(scores.begin(),scores.end(),std::greater<int>());
        int total = 0, excess = 0;
        for (int i = 0; i < 221; ++i) total += scores[i];
        for (int n : scores) excess += std::max(0,n-42);
        std::cout << e << " " << scores[0] << " " << scores[220] << " " << total << " " << excess << std::endl;
    }
}
