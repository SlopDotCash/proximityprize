// All positive Taylor bands, using exact triple counts and a monotone search.
// See docs/research/proximity-gap/monge-planes.md. Build with C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Count = int64_t;
using Table = vector<Count>;

static Table counts(int W, initializer_list<int> weights) {
    Table f(W + 1, 1);
    f[0] = 0;
    for (int k : weights)
        for (int j = k + 1; j <= W; ++j)
            f[j] += f[j - k];
    return f;
}
static Count at(const Table &f, int n) {
    assert(n < (int)f.size());
    return f[max(0, n)];
}

struct Triples {
    int a, u, beta;
    Table f, g;
    Triples(int W, int j, int a, int u)
        : a(a), u(u), beta(2 * a - u), f(counts(W, {j, a, u})), g(counts(W, {j, a, beta})) {}
    Count operator()(int L, int Q, int D) const {
        if (L <= 0 || D <= 0)
            return 0;
        Q = min(Q, (D + 1) / 2);
        return at(f, L) - at(f, L - u * Q) - at(g, L - a * D + beta * (Q - 1)) +
               at(g, L - a * D - beta);
    }
};

// Bound by individual plane intervals, before the reversed-weight test.
struct Projection {
    Table f4, f3, g4, g3, forward, adj;
    Projection(int W)
        : f4(counts(W, {4, 1, 2, 3})), f3(counts(W, {3, 1, 2, 2})), g4(counts(W, {4, 1, 2, 1})),
          g3(counts(W, {3, 1, 2, 1})), forward(counts(W, {1, 2, 3, 4})),
          adj(counts(W, {1, 2, 3, 2})) {}
    Count bound(int y, int M, int W, int c) {
        int Q = min(W + 1 - M, c + 1), D = W + 1 - M + c;
        int u = W - y + 1, X = min({M - 4 * u, y / 2, 3 * D / 2}),
            Y = min({M - c - 3 * u, y / 2, D});
        auto box = [](const Table &f, int L, int k, int n) { return at(f, L) - at(f, L - k * n); };
        int b = X - Y, k = clamp(b, 0, Q), v = X - 4 * b + k - 1;
        Count a = box(f3, Y, 2, Q);
        if (k > 0)
            a += box(f4, X, 3, k) - box(f3, Y, 2, k) + box(g3, v, 1, k) - box(g4, v, 1, k);
        Count cols = box(forward, y, 4, Q) - box(adj, y - 3 * D + 2 * (Q - 1), 2, Q);
        assert(a >= 0 && a <= cols);
        return cols - a;
    }
};

struct Board {
    Projection projected;
    int m, W, v, c;
    bool detail;
    Triples forward, reverse;
    array<Table, 4> pop;
    Table top, N, P, H;
    vector<int> left;
    Board(int m, int W, int v, int c, bool detail)
        : projected(W), m(m), W(W), v(v), c(c), detail(detail), forward(W, 2, 3, 4),
          reverse(2 * W + 2, 3, 2, 1), top(W + 2), N(W + 1), P(W + 2), H(W + 1), left(W + 2) {
        const int shifts[4][3] = {{0, -1, -1}, {1, 2, 3}, {3, 4, 5}, {6, -1, -1}};
        for (int b = 0; b < 4; ++b) {
            auto f = counts(W + 1, {1, 2, 3, b + 1});
            pop[b].resize(W + 2);
            for (int s : shifts[b])
                if (s >= 0)
                    for (int i = s; i <= W + 1; ++i)
                        pop[b][i] += f[i - s];
        }
        for (int x = 0; x <= W + 1; ++x)
            top[x] = population(x, W + 1);
    }
    Count population(int x, int L) const {
        auto full = [&](int b, int r) {
            return at(pop[0], r - b) - at(pop[1], r - 2 * b) + at(pop[2], r - 3 * b) -
                   at(pop[3], r - 4 * b);
        };
        return full(x, L) - full(max(0, x - c - 1), L - 4 * (c + 1));
    }
    // H[R] counts the columns left after imposing i >= y-R.
    void prepare(int M) {
        int z = W + 1 - M, Q = min(z, c + 1), D = z + c;
        Count current = top[0] - population(0, M);
        for (int R = 1; R <= W; ++R) {
            int U = 4 * m - 5 * M + 4 * R + 1;
            int d = clamp((3 * R - 2 * U + 3) / 5, 0, D);
            Count T = forward(R, Q, D) - forward(R, Q, d) + reverse(U, Q, d);
            assert(T >= 0 && (R == 1 || T >= H[R - 1] - H[R - 2]));
            H[R] = H[R - 1] + T;
        }
        for (int x = 0; x <= W; ++x) {
            Count next = top[x + 1] - population(x + 1, M);
            N[x] = current - next;
            assert(N[x] >= 0);
            P[x + 1] = P[x] + N[x];
            current = next;
        }
        assert(current == 0);
        int lo = 0, hi = W;
        Count last = 0;
        for (int k = 1; k <= W + 1; ++k) {
            Count a = N[lo] <= N[hi] ? N[lo++] : N[hi--];
            assert(a >= last);
            last = a;
            left[k] = lo;
        }
    }
    // h planes in [0,B]: take a prefix and a suffix, possibly empty.
    Count cost(int B, int h) const {
        assert(0 <= h && h <= B + 1);
        int l = min(h, left[h + W - B]);
        return P[l] + (P[B + 1] - P[B + 1 - h + l]);
    }
    void search(int M, int a, int b, int lo, int hi, __int128 &sum) {
        if (a > b)
            return;
        int y = (a + b) / 2, B = min(W, m + y - M);
        int p = max(lo, y - B - 1), q = min(hi, y);
        assert(p <= q && 0 <= B && B <= W);
        // Compare raw scores. Clipping early can change the monotone argmax.
        Count best = H[p] - cost(B, B + 1 - y + p);
        int arg = p;
        for (int r = p + 1; r <= q; ++r) {
            Count val = H[r] - cost(B, B + 1 - y + r);
            if (val > best) {
                best = val;
                arg = r;
            }
        }
        Count bound = H[y] - max(Count(0), best);
        assert(0 <= bound && bound <= min(P[B + 1], H[y]));
        Count separate = projected.bound(y, M, W, c);
        if (detail)
            cout << "block " << M << ' ' << y << ' ' << H[y] << ' ' << P[B + 1] << ' ' << arg << ' '
                 << bound << ' ' << separate << ' ' << min(bound, separate) << '\n';
        sum += min(bound, separate);
        search(M, a, y - 1, lo, arg, sum);
        search(M, y + 1, b, arg, hi, sum);
    }
    void run() {
        for (int M = 1; M <= W; ++M) {
            prepare(M);
            __int128 r = 0;
            int a = max(1, M - m), b = min(W, v + M - m);
            search(M, a, b, 0, W, r);
            assert(r >= 0 && r < ((__int128)1 << 63));
            cout << M << ' ' << max(0, b - a + 1) << ' ' << static_cast<Count>(r) << '\n';
        }
    }
};
int main(int argc, char **argv) {
    bool detail = argc == 2 && string(argv[1]) == "--detail";
    int m, W, v, c;
    if ((argc != 1 && !detail) || !(cin >> m >> W >> v >> c) || m < 1 || m > 100000 || W < 1 ||
        W > 10600 || v < 0 || v > 100000 || c < 0 || c > W) {
        cerr << "usage: monge_planes [--detail] with stdin 'm W v c' (1 <= m <= 100000, 1 <= W <= 10600, 0 <= v <= 100000, 0 <= c <= W)\n";
        return 2;
    }
    Board(m, W, v, c, detail).run();
}
