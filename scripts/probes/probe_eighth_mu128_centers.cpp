// Copyright (c) 2026 Proximity Prize contributors. SPDX-License-Identifier: MIT OR Apache-2.0
// Exact signed-support census on the complex 128th roots. See eighth-planar-progress.md.
// c++ -O3 -std=c++20 probe_eighth_mu128_centers.cpp -o /tmp/eighth128
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N = 128, D = N / 4;
#ifdef SECOND_MODULUS
constexpr int prime = 103;
#else
constexpr int prime = 101;
#endif

using Key = std::array<int, D>;
using Row = std::array<int, 96>;
using Mask = std::uint32_t;

struct Basis {
    int width;
    std::vector<Row> vectors;

    // The basis restricted to its free columns is an identity. Eliminating one
    // pivot leaves the other free columns unchanged.
    bool impose(const Row& row) {
        int pivot = -1;
        for (int j = int(vectors.size()) - 1; j >= 0; --j) {
            int dot = 0;
            for (int i = 0; i < width; ++i) dot += row[i] * vectors[j][i];
            if (dot % prime == 0) continue;
            if (pivot < 0) {
                pivot = j;
                int inv = 1;
                while ((1 + dot * inv) % prime != 0) ++inv;
                for (int i = 0; i < width; ++i)
                    vectors[j][i] = vectors[j][i] * inv % prime;
            } else {
                dot = (dot % prime + prime) % prime;
                for (int i = 0; i < width; ++i)
                    vectors[j][i] = (vectors[j][i] + dot * vectors[pivot][i]) % prime;
            }
        }
        if (pivot >= 0) vectors.erase(vectors.begin() + pivot);
        return !vectors.empty();
    }
};

struct Search {
    bool quarter;
    int width, half;
    Row data[N][D]{};
    Row balance{};
    long long nodes = 0, reps = 0, leaves = 0, vectors = 0;
    int maxdim = 0;
    std::set<Mask> visited;

    // With five common centres in one class mod 4, odd sites group into
    // quarters and the 2 mod 4 sites into pairs. Otherwise only odd pairs.
    int orbit(int j) const {
        if (!quarter) return j % 2 ? 64 + (j / 2) % 32 : j / 2;
        if (j % 2) return 48 + (j / 2) % 16;
        return j % 4 == 0 ? j / 4 : 32 + (j / 4) % 16;
    }

    bool symmetric(const Row& v) const {
        return std::equal(v.begin(), v.begin() + half, v.begin() + half);
    }

    explicit Search(bool q) : quarter(q), width(q ? 64 : 96), half(q ? 16 : 32) {
        // Primitive chord exponents, folded modulo inversion as in probe_mu64_seven_centers.cpp.
        Key unit[N]{};
        for (int k = 1; k < N; ++k) {
            int p = k & -k;
            for (int h = 0; h < p; ++h) {
                int u = k / p + h * N / p;
                ++unit[k][(std::min(u, N - u) - 1) / 2];
            }
        }
        for (int y = 0; y < N; ++y) {
            ++balance[orbit(y)];
            for (int x = 0; x < N; ++x)
                for (int r = 0; r < D; ++r)
                    data[x][r][orbit(y)] += unit[(x - y + N) % N][r];
        }
    }

    void evaluate(const Row& v) {
        ++vectors;
        Row w{};
        int mass = 0;
        for (int i = 0; i < width; ++i) {
            int t = (v[i] % prime + prime) % prime;
            if (t > 1 && t != prime - 1) return;
            w[i] = t == prime - 1 ? -1 : t;
            mass += w[i] * balance[i];
        }
        if (!mass && !symmetric(w))
            throw std::runtime_error("asymmetric balanced vector survived the filter");
    }

    // All ternary values on the free coordinates, modulo simultaneous negation.
    void enumerate(const Basis& b, Row& v, std::size_t depth, bool signed_yet) {
        if (depth == b.vectors.size()) {
            evaluate(v);
            return;
        }
        enumerate(b, v, depth + 1, signed_yet);
        for (int i = 0; i < width; ++i) v[i] += b.vectors[depth][i];
        enumerate(b, v, depth + 1, true);
        for (int i = 0; i < width; ++i) v[i] -= b.vectors[depth][i];
        if (signed_yet) {
            for (int i = 0; i < width; ++i) v[i] -= b.vectors[depth][i];
            enumerate(b, v, depth + 1, true);
            for (int i = 0; i < width; ++i) v[i] += b.vectors[depth][i];
        }
    }

    bool center(Basis& b, int x) {
        ++nodes;
        Row condition{};
        condition[orbit(x)] = 1;
        if (!b.impose(condition)) return false;
        for (int r = 0; r < D; ++r) {
            for (int i = 0; i < width; ++i) condition[i] = data[x][r][i] - data[0][r][i];
            if (!b.impose(condition)) return false;
        }
        return std::any_of(b.vectors.begin(), b.vectors.end(),
                           [&](const Row& v) { return !symmetric(v); });
    }

    // Extend to seven even centres, then one further even or odd centre.
    // If dimension is already small, directly test the larger partial kernel.
    void extend(const Basis& b, int left, int start, std::uint64_t mask) {
        if (b.vectors.size() <= 5 || left == 0) {
            ++leaves;
            maxdim = std::max(maxdim, int(b.vectors.size()));
            Row v{};
            enumerate(b, v, 0, false);
            return;
        }
        if (left == 1) {
            for (int i = 1; i < N; i += 2) {
                Basis next = b;
                if (center(next, i)) extend(next, 0, 1, mask);
            }
        }
        int step = quarter ? 1 : 2;
        for (int i = start; i < 64; i += step) {
            if (mask & (std::uint64_t(1) << i)) continue;
            Basis next = b;
            if (center(next, 2 * i))
                extend(next, left - 1, i + step, mask | (std::uint64_t(1) << i));
        }
    }

    // The anchor exponents are four times c. Rotation and odd multiplication
    // preserve complex constancy. The latter need not preserve finite-field rank.
    void anchors(const std::vector<int>& c) {
        Mask mask = 0;
        for (int i : c) mask |= Mask(1) << i;
        if (visited.count(mask)) return;
        for (int a : c) for (int u = 1; u < 32; u += 2) {
            Mask t = 0;
            for (int i : c) t |= Mask(1) << ((i + 32 - a) * u % 32);
            visited.insert(t);
        }
        ++reps;
        Basis b{width, std::vector<Row>(width)};
        for (int i = 0; i < width; ++i) b.vectors[i][i] = 1;
        b.impose(balance);
        std::uint64_t marked = 0;
        for (int i : c) {
            marked |= std::uint64_t(1) << (2 * i);
            if (!center(b, 4 * i)) return;
        }
        extend(b, quarter ? 3 : 4, 1, marked);
    }

    void run() {
        for (int a = 1; a < 32; ++a) for (int b = a + 1; b < 32; ++b)
            for (int c = b + 1; c < 32; ++c) {
                if (quarter) for (int d = c + 1; d < 32; ++d) anchors({0, a, b, c, d});
                else anchors({0, a, b, c});
            }
        if (visited.size() != (quarter ? 31465u : 4495u))
            throw std::runtime_error("incomplete anchor coverage");
        std::cout << "prime " << prime << ", anchor size " << (quarter ? 5 : 4)
                  << ", masks " << visited.size() << ", representatives " << reps
                  << ", nodes " << nodes << ", leaves " << leaves << ", maxdim " << maxdim
                  << ", vectors " << vectors << ", survivors 0" << std::endl;
    }
};
} // namespace

int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) {
        std::cerr << "usage: probe_eighth_mu128_centers (no arguments)\n";
        return 2;
    }
    Search(false).run();
    Search(true).run();
}
