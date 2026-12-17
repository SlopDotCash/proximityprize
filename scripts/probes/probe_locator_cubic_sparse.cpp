// Exact streaming elimination for probe_locator_cubic_matrix.py --sparse.
// Rows are kept only at their largest nonzero column, normalized to one.
// A single dense accumulator avoids modular inversions at every elimination.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
constexpr Word p = 65537;
constexpr int sites = 16, k = 4, m = 9, columns = 6435;
using Data = std::array<Word, sites>;
using Powers = std::array<int, k>;

Word inverse(Word x) {
    Word y = x;
    for (int i = 1; i < 16; ++i) y = y * y * x % p;
    if (y * x % p != 1) throw std::runtime_error("singular inverse");
    return y;
}

Data read_data() {
    Data a;
    for (auto &v : a) {
        if (!(std::cin >> v) || v >= p) throw std::runtime_error("invalid field element");
    }
    return a;
}

struct Echelon {
    std::array<Word, columns> row{};
    std::array<bool, columns> occupied{};
    std::array<std::vector<std::pair<int, Word>>, columns> lower;
    int rank = 0;

    void insert(int last) {
        // Each update adds at most (p-1)^2 to any entry. A row meets
        // at most 6435 pivots, so its accumulated entries fit in 45 bits.
        static_assert(sites * p + columns * (p - 1) * (p - 1) < (Word(1) << 45));
        for (int j = last; j >= 0; --j) {
            const Word lead = row[j] % p;
            if (!lead) continue;
            if (occupied[j]) {
                for (const auto &[i, v] : lower[j]) row[i] += (p - lead) * v;
            } else {
                const Word scale = inverse(lead);
                for (int i = 0; i < j; ++i) {
                    const Word v = row[i] % p * scale % p;
                    if (v) lower[j].emplace_back(i, v);
                }
                occupied[j] = true;
                ++rank;
                break;
            }
        }
        std::fill_n(row.begin(), last + 1, 0);
    }
};

void solve(const Data &x, const Data &y, const Data &v) {
    // Use exponent vectors, independent of the sorted-index implementation.
    std::map<Powers, int> offsets;
    std::vector<Powers> order;
    for (int d = 0; d <= m; ++d)
        for (int a = d; a >= 0; --a)
            for (int b = d - a; b >= 0; --b)
                for (int c = d - a - b; c >= 0; --c) {
                    order.push_back(Powers{a, b, c, d - a - b - c});
                    offsets.emplace(order.back(), m * offsets.size());
                }
    if (m * offsets.size() != columns) throw std::runtime_error("column count");
    Word powers[sites][k + m - 1];
    Data weighted{};
    for (int s = 0; s < sites; ++s) {
        powers[s][0] = 1;
        for (int j = 1; j < k + m - 1; ++j) powers[s][j] = powers[s][j-1] * x[s] % p;
        Word der = 1;
        for (int i = 0; i < sites; ++i)
            if (i != s) der = der * (x[s] + p - x[i]) % p;
        weighted[s] = v[s] * inverse(der) % p;
    }

    Echelon matrix;
    int count = 0;
    for (const Powers &h : order) {
        const int start = offsets.at(h);
        if (h[0] + h[1] + h[2] + h[3] == m) continue;
        int next[k], last = start + m - 1;
        for (int i = 0; i < k; ++i) {
            Powers t = h;
            ++t[i];
            next[i] = offsets.at(t);
            last = std::max(last, next[i] + m - 1);
        }
        for (int s = 0; s < sites; ++s) {
            for (int j = 0; j < m; ++j) {
                matrix.row[start+j] = (p - y[s]) * powers[s][j] % p;
                for (int i = 0; i < k; ++i)
                    matrix.row[next[i]+j] = powers[s][i+j];
            }
            matrix.insert(last);
            ++count;
        }
    }
    if (count != 7920) throw std::runtime_error("row count");
    const int before = matrix.rank;
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < m; ++j)
            for (int s = 0; s < sites; ++s)
                matrix.row[j] += weighted[s] * powers[s][i+j] % p;
        matrix.insert(m - 1);
    }
    std::cout << columns - before << ' ' << matrix.rank - before << '\n';
}
} // namespace

int main() {
    const Data x = read_data();
    for (int i = 0; i < 32; ++i) {
        const Data y = read_data();
        solve(x, y, read_data());
    }
    return 0;
}
