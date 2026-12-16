// Exact rank savings for the plane argument in filtered-incidence.md.
// Read m W c, then one triple (t, first y, excluded end) per degree.
// Each line of output is the sum for just that degree.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <vector>

using std::max;
using std::min;
using Count = std::int64_t;
using Table = std::vector<Count>;

// The cutoff is strict. Multiplication by 1/(1-X^w) uses one prefix scan.
static Table counts(int n, std::initializer_list<int> weights) {
    Table a(n + 1, 1);
    a[0] = 0;
    for (int w : weights)
        for (int i = w + 1; i <= n; ++i)
            a[i] += a[i - w];
    return a;
}

static Count at(const Table &a, int i) { return i <= 0 ? 0 : a.at(i); }

int main(int argc, char **argv) {
    (void)argv;
    int m, W, c;
    if (argc != 1 || !(std::cin >> m >> W >> c)) {
        std::cerr << "usage: adaptive_planes with stdin 'm W c' then 't first end' triples\n";
        return 2;
    }
    // A single table is bounded by binom(4W+12,4). Each charge for
    // W planes is at most W*binom(W+3,3). Aggregate rows in Python.
    if (!(1 <= m && m <= 20000 && 1 <= W && W <= 12000 && 0 <= c && c <= W)) {
        std::cerr << "usage: adaptive_planes with stdin 'm W c' (1 <= m <= 20000, 1 <= W <= 12000, 0 <= c <= W)\n";
        return 2;
    }
    const auto F = counts(W, {1, 2, 3, 4});
    const auto J = counts(W, {1, 2, 3, 2});
    const auto T = counts(W, {2, 3, 4});
    const int limit = 4 * W + 8;
    auto G = counts(limit, {1, 2, 3});
    auto H = counts(limit, {1, 1, 2});
    std::vector<int> gi(W + 1), hi(W + 1);
    for (int r = 1; r <= W; ++r) {
        gi[r] = std::upper_bound(G.begin(), G.end(), T[r]) - G.begin() - 1;
        hi[r] = std::upper_bound(H.begin(), H.end(), T[r]) - H.begin() - 1;
    }
    auto U = G;
    for (int i = 1; i <= limit; ++i) U[i] += U[i - 1];
    for (int i = 4; i <= limit; ++i) G[i] += G[i - 4];
    for (int i = 3; i <= limit; ++i) H[i] += H[i - 3];

    int t, first, end;
    while (std::cin >> t >> first >> end) {
        if (!(0 <= t && t <= 40000)) {
            std::cerr << "usage: adaptive_planes with stdin 't first end' triples (0 <= t <= 40000)\n";
            return 2;
        }
        std::uint64_t total = 0;
        for (int y = first; y < end; ++y) {
            const int M = m + y - t;
            if (!(1 <= y && y <= W && 1 <= M && M <= W)) {
                std::cerr << "usage: adaptive_planes with stdin 't first end' triples (1 <= first, 1 <= m + y - t <= W)\n";
                return 2;
            }
            if (M > 4 * t) continue;
            const int z = W + 1 - M, q = min(z, c + 1), h0 = z + c;
            const int A = max((M + 3) / 4, (M - c + 2) / 3), B = min(t, W);
            const int Y = min(y, (4 * t - M) / 4 + 1);
            const int d = Y - max(0, B - A + 1);
            if (d <= 0) continue;

            // The candidate choices affect strength only. All are legal.
            Count best = 0;
            for (int scale : {1, 3, 4, 5, 6, 8, 12}) {
                const int R = min(Y, scale * d), n = R - d;
                const Count columns = F[R] - at(F, R - 4 * q)
                    - at(J, R - 3 * h0 + 2 * q - 2) + at(J, R - 3 * h0 - 2);
                assert(columns >= 0);
                if (n == 0) {
                    best = max(best, columns);
                } else {
                    const int g = 4 * A - M, p = 3 * A + c - M, u = W - B;
                    for (int guess : {(n + u - g + 4) / 5, (7 * (n + u) - 10 * p + 30) / 37}) {
                        const int l = std::clamp(guess, 0, n), h = n - l;
                        // The first x, b or v planes pay population. Each
                        // later plane pays the restriction dimension T[R].
                        const int x = std::clamp((gi[R] - g + 3) / 4, 0, l);
                        const int b = std::clamp((hi[R] - p + 2) / 3, 0, l);
                        const int v = std::clamp(gi[R] - u, 0, h);
                        const Count lo = at(G, 4 * x + g - 3) - at(G, g - 3) + (l - x) * T[R];
                        const Count cap = at(H, 3 * b + p - 2) - at(H, p - 2) + (l - b) * T[R];
                        const Count up = U[v + u] - U[u] + (h - v) * T[R];
                        best = max(best, columns - min(lo, cap) - up);
                    }
                }
                if (R == Y) break;
            }
            total += best;
        }
        std::cout << total << '\n';
    }
}
