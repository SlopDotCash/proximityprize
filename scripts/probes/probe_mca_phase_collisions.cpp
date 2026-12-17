// Finite Fourier transform of the ordered-pair recurrence.
// Input and CRT reconstruction in probe_mca_phase_collisions.py.
// For h < H, each cell sums at most 200^2 terms for each activity.
// Combined weight <= 5 * 200^2 * 2^46 < 2^64. At the top, each
// inner sum has <= 335 terms and each dot product is reduced separately.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using Word = uint32_t;
using Wide = uint64_t;
using Row = vector<Word>;
using Triple = array<Row, 3>;
struct Edge {
    int s, x, y;
};
struct Stage {
    int n, r;
    vector<Edge> edges[2];
};
vector<Stage> tree;
Word p;
Word phase[256];

Row reduce(const vector<Wide> &a, Word shift) {
    Row r(a.size());
    for (size_t i = 0; i < a.size(); ++i)
        r[i] = ((a[i] % p) * shift) % p;
    return r;
}

// Fields in a triple are A, A+B and A+bar(B).
Triple at(int h, int j) {
    if (!h)
        return {Row{1}, Row{1}, Row{1}};
    auto l = at(h - 1, j / 2);
    auto r = at(h - 1, 128 - j / 2);
    auto &stage = tree[h];
    int n = stage.n, m = stage.r;
    const auto &e = stage.edges[0], &f = stage.edges[1];
    vector<Wide> a(m * m), b(m * m), c(m * m);
    for (auto [s, x, y] : e) {
        for (auto [t, i, k] : e)
            a[s * m + t] += Wide(l[0][x * n + i]) * r[0][y * n + k];
        for (auto [t, i, k] : f) {
            b[s * m + t] += Wide(l[1][x * n + i]) * r[2][y * n + k];
            c[s * m + t] += Wide(l[2][x * n + i]) * r[1][y * n + k];
        }
    }
    for (auto [s, x, y] : f)
        for (auto [t, i, k] : f)
            a[s * m + t] +=
                Wide(l[1][x * n + i] + l[2][x * n + i]) * (r[1][y * n + k] + r[2][y * n + k]);
    Row A = reduce(a, 1), B = reduce(b, phase[64 + j / 2]), C = reduce(c, phase[192 - j / 2]);
    // Transpose supplies the other mixed-activity transition.
    for (int s = 0; s < m; ++s)
        for (int t = 0; t <= s; ++t) {
            int i = s * m + t, k = t * m + s;
            B[i] = B[k] = (A[i] + B[i] + B[k]) % p;
            C[i] = C[k] = (A[i] + C[i] + C[k]) % p;
        }
    return {std::move(A), std::move(B), std::move(C)};
}

Wide top(const Row &a, const Row &b, int d, int e) {
    const auto &t = tree.back();
    int n = t.n;
    vector<Word> inner(n * n);
    for (auto [s, x, y] : t.edges[d])
        for (int i = 0; i < n; ++i)
            inner[y * n + i] += a[x * n + i];
    for (auto &z : inner)
        z %= p;
    Wide total = 0;
    for (auto [s, i, k] : t.edges[e]) {
        Wide dot = 0;
        for (int j = 0; j < n; ++j)
            dot += Wide(inner[j * n + i]) * b[j * n + k];
        total += dot % p;
    }
    return total % p;
}

int main() {
    int H;
    cin >> H;
    assert(H >= 1 && H <= 6);
    tree.resize(H + 1);
    for (int h = 1; h <= H; ++h) {
        auto &t = tree[h];
        int count;
        cin >> t.n >> t.r >> count;
        assert(count <= 2 * t.n * t.n);
        vector<int> sizes[2] = {vector<int>(t.r), vector<int>(t.r)};
        while (count--) {
            int d, s, x, y;
            cin >> d >> s >> x >> y;
            assert(cin && 0 <= d && d <= 1 && 0 <= s && s < t.r);
            assert(0 <= x && x < t.n && 0 <= y && y < t.n);
            t.edges[d].push_back({s, x, y});
            if (h < H)
                assert(++sizes[d][s] <= 200);
        }
        assert(t.n <= 335 && t.n == (h == 1 ? 1 : tree[h - 1].r));
    }
    // The root can have either sign in the variant with eighth-root padding.
    // The Python verifier enumerates its two local sign choices explicitly.
    int n;
    cin >> n;
    vector<array<int, 6>> terms(n);
    for (auto &term : terms) {
        for (auto &x : term)
            cin >> x;
        auto [d, e, l, r, q, m] = term;
        assert(0 <= d && d < 2 && 0 <= e && e < 2 && 0 <= l && l < 3 && 0 <= r && r < 3);
        assert(-1 <= q && q <= 1 && 1 <= m && m <= 256);
    }
    Word root;
    while (cin >> p >> root) {
        assert(p < (1u << 23));
        Wide sum = 0;
        for (int u : {0, 1, 2, 4, 8, 16, 32, 64}) {
            Word z = 1;
            for (int k = 0; k < u; ++k)
                z = Wide(z) * root % p;
            phase[0] = 1;
            for (int a = 1; a < 256; ++a)
                phase[a] = Wide(phase[a - 1]) * z % p;
            auto L = at(H - 1, 32), R = at(H - 1, 96);
            for (auto t : {&L, &R})
                for (int j : {1, 2})
                    for (size_t i = 0; i < (*t)[0].size(); ++i)
                        (*t)[j][i] = ((*t)[j][i] + p - (*t)[0][i]) % p;
            Wide v = 0;
            for (auto [d, e, l, r, q, m] : terms) {
                Wide count = top(L[l], R[r], d, e);
                v = (v + count * phase[(256 + 96 * q) % 256] * m) % p;
            }
            sum += v * (u == 0 ? 1 : 64 / u);
            if (!u)
                cout << p << " " << v << " " << flush;
        }
        cout << sum % p << endl;
    }
}
