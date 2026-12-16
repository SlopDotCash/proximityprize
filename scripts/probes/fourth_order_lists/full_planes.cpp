// Exact rank savings for the plane argument in coupled-incidence.md.
// Read m W c, then one triple (t, first y, excluded end) per degree.
// Each line of output is the sum for just that degree.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <stdexcept>
#include <string>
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
    if (argc > 2) {
        std::cerr << "usage: full_planes [stride] with stdin 'm W c'\n";
        return 2;
    }
    int stride = 32;
    try {
        if (argc == 2) {
            std::size_t used = 0;
            stride = std::stoi(argv[1], &used);
            if (used != std::string(argv[1]).size())
                throw std::invalid_argument("stride");
        }
    } catch (...) {
        std::cerr << "usage: full_planes [stride] with stdin 'm W c' (stride a positive integer)\n";
        return 2;
    }
    if (stride <= 0) {
        std::cerr << "usage: full_planes [stride] with stdin 'm W c' (stride a positive integer)\n";
        return 2;
    }

    int m, W, c;
    if (!(std::cin >> m >> W >> c)) {
        std::cerr << "usage: full_planes [stride] with stdin 'm W c'\n";
        return 2;
    }
    // A single table is bounded by binom(4W+12,4). Each charge for
    // W planes is at most W*binom(W+3,3). Aggregate rows in Python.
    if (!(1 <= m && m <= 20000 && 1 <= W && W <= 12000 && 0 <= c && c <= W)) {
        std::cerr << "usage: full_planes [stride] with stdin 'm W c' (1 <= m <= 20000, 1 <= W <= 12000, 0 <= c <= W)\n";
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
    for (int i = 1; i <= limit; ++i)
        U[i] += U[i - 1];
    for (int i = 4; i <= limit; ++i)
        G[i] += G[i - 4];
    for (int i = 3; i <= limit; ++i)
        H[i] += H[i - 3];

    // Exact interval population sums, using four strided prefix tables.
    const auto pg = counts(limit, {1, 2, 3});
    std::vector<Table> prefix(5, pg);
    for (int step = 1; step <= 4; ++step)
        for (int i = step; i <= limit; ++i)
            prefix[step][i] += prefix[step][i - step];
    auto seqG = [&](int lo, int hi, int intercept, int step) {
        if (lo >= hi)
            return Count(0);
        return at(prefix[step], intercept - step * lo) - at(prefix[step], intercept - step * hi);
    };
    auto uncSum = [&](int lo, int hi, int intercept, int shift) {
        lo = max(lo, shift);
        if (lo >= hi)
            return Count(0);
        Count ans = 0;
        for (int mask = 0; mask < 8; ++mask) {
            int k = 0, j = 0;
            for (int q = 1; q <= 3; ++q)
                if (mask & (1 << (q - 1)))
                    ++k, j += q;
            ans += (k % 2 ? -1 : 1) * seqG(lo, hi, intercept + k * shift - j, k + 1);
        }
        return ans;
    };
    auto popSum = [&](int lo, int hi, int M) {
        return uncSum(lo, hi, W + 1, 0) - uncSum(lo, hi, M, 0) -
               uncSum(lo, hi, W + 1 - 3 * (c + 1), c + 1) + uncSum(lo, hi, M - 3 * (c + 1), c + 1);
    };
    const auto RD = counts(limit, {4, 5, 10, 15}), RH = counts(limit, {4, 5, 10, 5});
    const auto DD = counts(limit, {1, 1, 2, 3}), DH = counts(limit, {1, 1, 2, 1});
    const auto TT = counts(limit, {2, 3, 4}), TV = counts(limit, {2, 3, 2});
    auto constrained = [&](const Table &f, const Table &h, int L, int Q, int D, int wr, int wa,
                           int beta) {
        return at(f, L) - at(f, L - wr * Q) - at(h, L - wa * D + beta * (Q - 1)) +
               at(h, L - wa * D - beta);
    };
    int t, first, end;
    while (std::cin >> t >> first >> end) {
        assert(0 <= t && t <= 40000);
        assert(first >= end || (1 <= first && end <= W + 1));
        std::uint64_t total = 0, added = 0;
        int selected = 0, improved = 0;
        for (int y = first; y < end; ++y) {
            const int M = m + y - t;
            assert(1 <= y && y <= W && 1 <= M && M <= W);
            if (M > 4 * t)
                continue;
            const int z = W + 1 - M, q = min(z, c + 1), h0 = z + c;
            const int A = max((M + 3) / 4, (M - c + 2) / 3), B = min(t, W);
            const int Y = min(y, (4 * t - M) / 4 + 1);
            const int d = Y - max(0, B - A + 1);
            // The full cutoff can help even when d <= 0.

            // The candidate choices affect strength only. All are legal.
            Count best = 0;
            for (int scale : {1, 3, 4, 5, 6, 8, 12}) {
                if (d <= 0)
                    break;
                const int R = min(Y, scale * d), n = R - d;
                const Count columns =
                    F[R] - at(F, R - 4 * q) - at(J, R - 3 * h0 + 2 * q - 2) + at(J, R - 3 * h0 - 2);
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
                if (R == Y)
                    break;
            }
            total += best;
            if ((end - 1 - y) % stride != 0)
                continue;
            ++selected;
            const int S = max(0, B - A + 1), df = y - S;
            const Count penalty = constrained(RD, RH, 4 * y - 4 - 4 * t + M, q, h0, 15, 10, 5) +
                                  constrained(DD, DH, y - t - 1, q, h0, 3, 2, 1);
            assert(penalty >= 0);
            Count fullbest = best;
            std::vector<int> candidates;
            for (int scale : {1, 2, 3, 4, 5, 6, 8, 12})
                candidates.push_back(min(y, scale * max(1, df)));
            for (int part : {1, 2, 3, 4, 5, 6, 7, 8})
                candidates.push_back(y * part / 8);
            std::sort(candidates.begin(), candidates.end());
            candidates.erase(std::unique(candidates.begin(), candidates.end()), candidates.end());
            for (int R : candidates) {
                if (R < max(1, df) || R > y)
                    continue;
                int n = R - df;
                if (n < 0 || n > S)
                    continue;
                Count cols = constrained(F, J, R, q, h0, 4, 3, 2) - penalty;
                if (cols <= fullbest)
                    continue;
                Count tr = constrained(TT, TV, R, q, h0, 4, 3, 2);
                int g = 4 * A - M, p = 3 * A + c - M, u = W - B;
                auto group = [&](int lo, int hi) {
                    if (lo >= hi)
                        return Count(0);
                    int mid = (lo + hi) / 2;
                    Count x = popSum(lo, mid, M), z = popSum(mid, hi, M);
                    assert(x >= 0 && z >= 0);
                    return min(x, (mid - lo) * tr) + min(z, (hi - mid) * tr);
                };
                for (int guess : {(n + u - g + 4) / 5, (7 * (n + u) - 10 * p + 30) / 37, n / 5, n / 4,
                                  n / 3, n / 2}) {
                    int l = std::clamp(guess, 0, n), h = n - l;
                    Count cost = group(A, A + l) + group(B - h + 1, B + 1);
                    fullbest = max(fullbest, cols - cost);
                }
            }
            added += fullbest - best;
            improved += fullbest > best;
        }
        std::cout << total << ' ' << added << ' ' << selected << ' ' << improved << '\n';
    }
}
