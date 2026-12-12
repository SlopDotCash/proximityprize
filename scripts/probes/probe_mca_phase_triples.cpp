// Moments with one feasible orientation and the rest subject to parity.
// The compressed automaton on the first orientation is generated in Python.
// Each step has at most eight choices for either child. After reduction
// each matrix contraction sums at most 100000 products below 2^46.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint32_t;
using Wide = uint64_t;
struct Stage {
    int n;
    vector<array<int, 3>> edges[2];
};
Stage stages[7];
struct Step {
    int q, b;
    vector<int> l, r;
};
struct Freq {
    int weight;
    int val[7];
};
vector<Step> steps;
vector<Freq> freqs;
int states, zero, lanes;
Word root[256], p;
using Rows = vector<Word>;
Rows visit(int h, int j, const Freq &f, int signs) {
    auto &stage = stages[h];
    int m = stage.n;
    Rows out(m * states * lanes);
    if (!h) {
        out[zero * lanes] = 1;
        return out;
    }
    Rows l = visit(h - 1, j / 2, f, signs), r = visit(h - 1, 128 - j / 2, f, signs);
    int n = stages[h - 1].n;
    // The lane records the common path parity in all but the first copy.
    vector<Wide> temp(m * states * lanes);
    Rows x(n), y(n);
    for (auto &step : steps) {
        int b = step.b, act = 1 - (b & 1);
        for (int t = 0; t < lanes; ++t) {
            int idx = step.q * lanes + t;
            int z = t ^ (b >> 1);
            fill(x.begin(), x.end(), 0);
            fill(y.begin(), y.end(), 0);
            for (auto a : step.l)
                for (int i = 0; i < n; ++i)
                    x[i] += l[(a * lanes + z) * n + i];
            for (auto a : step.r)
                for (int i = 0; i < n; ++i)
                    y[i] += r[(a * lanes + z) * n + i];
            for (auto &a : x)
                a %= p;
            for (auto &a : y)
                a %= p;
            Wide *dst = temp.data() + idx * m;
            for (auto [i, k, s] : stage.edges[act])
                dst[s] += Wide(x[i]) * y[k];
        }
        Word factor = root[(64 + j / 2) * f.val[step.q] % 256];
        if (__builtin_parity(signs & (b >> 1)))
            factor = p - factor;
        for (int i = step.q * lanes * m; i < (step.q + 1) * lanes * m; ++i) {
            out[i] = (out[i] + (temp[i] % p) * factor) % p;
            temp[i] = 0;
        }
    }
    return out;
}

struct Top {
    int l, q, b;
    vector<int> rs;
};
vector<Top> top;

Word count(const Freq &f, int signs) {
    Rows L = visit(5, 32, f, signs), R = visit(5, 96, f, signs);
    int n = stages[5].n;
    Rows y(n);
    Wide sum = 0;
    for (auto &term : top) {
        int b = term.b >> 1;
        Word factor = root[96 * f.val[term.q] % 256];
        if (__builtin_parity(signs & b))
            factor = p - factor;
        fill(y.begin(), y.end(), 0);
        for (int u : term.rs)
            for (int i = 0; i < n; ++i)
                y[i] += R[(u * lanes + b) * n + i];
        for (auto &z : y)
            z %= p;
        Word *x = L.data() + (term.l * lanes + b) * n;
        Wide dot = 0;
        for (auto [i, k, s] : stages[6].edges[1 - (term.b & 1)])
            dot += Wide(x[i]) * y[k];
        sum = (sum + (dot % p) * factor) % p;
    }
    return sum;
}
int main() {
    stages[0].n = 1;
    for (int h = 1; h <= 6; ++h) {
        int e;
        cin >> stages[h].n >> e;
        while (e--) {
            int x, y, s, d;
            cin >> x >> y >> s >> d;
            assert(cin && x >= 0 && y >= 0 && s >= 0 && d >= 0 && d < 2);
            assert(x < stages[h - 1].n && y < stages[h - 1].n && s < stages[h].n);
            stages[h].edges[d].push_back({x, y, s});
        }
        for (auto &z : stages[h].edges)
            assert(z.size() <= 100000);
    }
    int ns, nf;
    cin >> states >> zero >> lanes >> ns >> nf;
    assert(0 <= zero && zero < states && states <= 7 && 1 <= lanes && lanes <= 4);
    assert(0 < nf && nf <= 16384);
    steps.resize(ns);
    freqs.resize(nf);
    for (auto &e : steps) {
        cin >> e.q >> e.b;
        assert(e.q >= 0 && e.q < states && e.b >= 0 && e.b < 2 * lanes);
        for (auto v : {&e.l, &e.r}) {
            int n;
            cin >> n;
            assert(n > 0 && n <= 8);
            v->resize(n);
            for (auto &x : *v) {
                cin >> x;
                assert(0 <= x && x < states);
            }
        }
    }
    for (auto &f : freqs) {
        cin >> f.weight;
        assert(0 < f.weight && f.weight <= 16384);
        for (int i = 0; i < states; ++i) {
            cin >> f.val[i];
            assert(f.val[i] >= 0 && f.val[i] < 256);
        }
    }
    int nt;
    cin >> nt;
    while (nt--) {
        int l, r, b, q, m;
        cin >> l >> r >> b >> q >> m;
        assert(cin && 0 <= l && l < states && 0 <= r && r < states && 0 <= q && q < states);
        assert(0 <= b && b < 2 * lanes && m > 0);
        auto it = find_if(top.begin(), top.end(),
                          [=](auto &t) { return t.l == l && t.q == q && t.b == b; });
        if (it == top.end()) {
            top.push_back({l, q, b, {}});
            it = prev(top.end());
        }
        for (int j = 0; j < m; ++j)
            it->rs.push_back(r);
        assert(it->rs.size() <= 125);
    }
    Word z;
    while (cin >> p >> z) {
        assert(p < (1u << 23));
        root[0] = 1;
        for (int i = 1; i < 256; ++i)
            root[i] = Wide(root[i - 1]) * z % p;
        Wide sum = 0;
        for (auto &f : freqs)
            for (int s = 0; s < lanes; ++s)
                sum += f.weight * Wide(count(f, s));
        cout << p << " " << sum % p << endl;
    }
}
