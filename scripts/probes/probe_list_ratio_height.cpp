// Sieve modular coincidences of ratios of cubic locators on 256th roots.
// Input consists of two tables of integer upper bounds prepared in Python.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
using u64 = std::uint64_t;
constexpr int n = 256;
constexpr int precision = 1024;
constexpr int bits = 18;
u64 chord[n], left_side[n][64], right_side[n][64];
int logs[2048];
int weight(int j) {
    return j & -j;
}

// Upper bound for 1024 log2(x / 2^(3*bits)) from the leading 11 bits.
int charge(u64 x) {
    if (!x) std::exit(2);
    int top = 63 - __builtin_clzll(x);
    int m = static_cast<int>(top < 10 ? x << (10-top) : x >> (top-10));
    return precision*(top-3*bits) + logs[m];
}
}  // namespace

int main() {
    for (u64 &v : chord)
        if (!(std::cin >> v) || v > (4U << bits)) return 1;
    for (int m=1024; m<2048; ++m)
        if (!(std::cin >> logs[m]) || logs[m]<0 || logs[m]>precision) return 1;
    for (int d=1; d<=128; d*=2) {
        for (int i=1; i<n; ++i) for (int u=0; u<64; ++u) {
            left_side[i][u] = chord[i*(2*u+1)%n];
            right_side[i][u] = chord[(i+n-d)*(2*u+1)%n];
        }
        int count = 0;
        for (int i=1; i<n; ++i) if (i!=d)
            for (int j=i+1; j<n; ++j) if (j!=d) {
                u64 a[64], b[64];
                for (int u=0; u<64; ++u) {
                    a[u] = left_side[i][u]*left_side[j][u];
                    b[u] = right_side[i][u]*right_side[j][u];
                }
                for (int k=j+1; k<n; ++k) if (k!=d) {
                    int h = -precision*std::min(weight(i)+weight(j)+weight(k),
                        weight(i+n-d)+weight(j+n-d)+weight(k+n-d));
                    for (int u=0; u<64; ++u)
                        h += charge(a[u]*left_side[k][u]+b[u]*right_side[k][u]);
                    ++count;
                    if (d == 128) {
                        if (h >= 286*precision) return 5;
                        continue;
                    }
                    if (h >= 274*precision) return 3;
                    if (h >= 234*precision)
                        std::cout << d << ' ' << i << ' ' << j << ' ' << k << ' ' << h << '\n';
                }
            }
        if (count!=254*253*252/6) return 4;
    }
}
