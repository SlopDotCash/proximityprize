// Copyright (c) 2026 Proximity Prize Contributors.
// SPDX-License-Identifier: MIT OR Apache-2.0
// Exclusion screen only. The Python driver checks all positive orbits exactly.
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Word = std::array<int, 16>;
constexpr int p = 65537;
int mod(long long x) { x %= p; return int(x < 0 ? x + p : x); }
int power(int a, int n) {
    int b = 1;
    for (; n; n >>= 1, a = mod(1LL*a*a)) if (n & 1) b = mod(1LL*b*a);
    return b;
}
int size(int mask) { return __builtin_popcount(unsigned(mask)); }
int main() {
    std::array<int, p> inverse{};
    Word x{};
    for (int i = 1; i < p; ++i) inverse[i] = power(i, p-2);
    for (int i = 0; i < 16; ++i) x[i] = power(3, 4096*i);
    assert(power(x[1], 8) == p-1);
    std::vector<int> pairs;
    std::map<int, Word> locator;
    for (int mask = 0; mask < 65536; ++mask) if (size(mask) == 2) {
        pairs.push_back(mask);
        for (int j = 0; j < 16; ++j) {
            int v = 1;
            for (int i = 0; i < 16; ++i) if (mask >> i & 1) v = mod(1LL*v*(x[j]-x[i]));
            locator[mask][j] = v;
        }
    }
    std::set<std::array<int, 6>> patterns;
    long long trials = 0;
    // Affine exponent changes put the first pair at {0,b}, b=1,2,4,8.
    for (int b : {1, 2, 4, 8}) {
        int I = 1 | (1 << b);
        const auto &A = locator.at(I);
        for (int J : pairs) if (!(I & J)) {
            const auto &B = locator.at(J);
            std::map<int, int> ratios;
            for (int j = 0; j < 16; ++j) if (!((I | J) >> j & 1))
                ratios[mod(1LL*A[j]*inverse[B[j]])] |= 1 << j;
            for (auto [c, K] : ratios) if (size(K) == 2) {
                int used = I | J | K;
                for (int C : pairs) if (!(C & used)) {
                    const auto &D = locator.at(C);
                    std::map<int, int> next;
                    for (int j = 0; j < 16; ++j) if (!((used | C) >> j & 1))
                        next[mod(1LL*A[j]*inverse[D[j]])] |= 1 << j;
                    for (auto [d, L] : next) if (size(L) == 2) {
                        ++trials;
                        int M = 0;
                        for (int j = 0; j < 16; ++j)
                            if (mod(1LL*d*D[j]) == mod(1LL*c*B[j])) M |= 1 << j;
                        if (size(M) == 2 && !(M & (used | C | L)))
                            patterns.insert({I, J, C, K, L, M});
                    }
                }
            }
        }
    }
    assert(trials == 8848 && patterns.size() == 464);
    std::cout << "trials " << trials << " patterns " << patterns.size() << '\n';
    for (const auto &pattern : patterns) {
        std::cout << "pattern";
        for (int mask : pattern) std::cout << ' ' << mask;
        std::cout << '\n';
    }
}
