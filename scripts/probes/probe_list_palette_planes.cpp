// C++17, integer verification of the rank-three bound in list-palette-planes.md.
// clang++ -O3 -std=c++17 probe_list_palette_planes.cpp -o /tmp/palette-planes
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int q = 257, limit = 46;
using Point = std::array<int, 3>;
using Id = std::uint16_t;
struct Edge {
    Point first, second;
    int i, j;
};
int inv[q], root[256];
int ratio[8][256];
int mod(int x) { return (x % q + q) % q; }
std::vector<Edge> edges;

Point point(int i, int j, int t) {
    int v = inv[ratio[t][i] * ratio[t][j] % q];
    Point p{};
    for (int k = 1; k <= 3; ++k)
        p[k-1] = v * ratio[t+k][i] * ratio[t+k][j] % q;
    return p;
}

void grid(int d) {
    edges.clear();
    for (int t = 0; t < 8; ++t) {
        const int a = root[d*(2*t+1)%256];
        for (int i = 1; i < 256; ++i) {
            int x = root[i*(2*t+1)%256];
            ratio[t][i] = mod((a-x)*inv[mod(1-x)]);
        }
    }
    for (int i = 1; i < 256; ++i) if (i != d)
        for (int j = i+1; j < 256; ++j) if (j != d && (i+j)%256 != d)
            edges.push_back({point(i,j,0),point(i,j,4),i,j});
    if (edges.size() != (d == 1 ? 32004 : 32005)) std::exit(1);
}

// Second projection. After removing duplicate points, use bins so that
// a plane with too many points contains two in the same bin. Planes
// through their line are indexed by a direction in the quotient.
bool sparse_again(const Id *bucket, int n) {
    std::vector<Point> ps;
    for (int i = 0; i < n; ++i) ps.push_back(edges[bucket[i]].second);
    std::sort(ps.begin(), ps.end());
    ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
    int m = int(ps.size()), bins = limit - (n-m);
    if (bins < 1) return false;
    for (int i = 0; i < m; ++i) for (int j = i+bins; j < m; j += bins) {
        int k = 0;
        while (ps[i][k] == ps[j][k]) ++k;
        const int u = (k+1)%3, v = (k+2)%3;
        int den = inv[mod(ps[j][k]-ps[i][k])];
        int a = mod(den*(ps[j][u]-ps[i][u]));
        int b = mod(den*(ps[j][v]-ps[i][v]));
        int count[q+1] = {}, line = 0;
        for (auto p : ps) {
            int t = p[k]-ps[i][k];
            int x = mod(p[u]-ps[i][u]-a*t), y = mod(p[v]-ps[i][v]-b*t);
            if (x) ++count[y*inv[x]%q];
            else if (y) ++count[q];
            else ++line;
        }
        if (line + *std::max_element(count,count+q+1) > bins) return false;
    }
    return true;
}

// A spanning forest can contribute at most 32 edges on 33 sites.
int find_root(int *parent, int i) {
    while (parent[i] != i) i = parent[i];
    return i;
}
bool sparse(const Id *bucket, int n) {
    int parent[256];
    for (int i = 0; i < 256; ++i) parent[i] = i;
    int remaining = limit-32;
    for (int t = 0; t < n; ++t) {
        const auto &e = edges[bucket[t]];
        int i = find_root(parent,e.i), j = find_root(parent,e.j);
        if (i != j) parent[i] = j;
        else if (--remaining < 0) return false;
    }
    return true;
}

Id table[q][1024];
void verify(int d) {
    grid(d);
    int again = 0, largest = 0, checked = 0;
    for (int k = -1; k < q; ++k) for (int b = k < 0 ? -1 : 0; b < q; ++b) {
        int count[q] = {};
        for (Id h = 0; h < edges.size(); ++h) {
            auto [x,y,z] = edges[h].first;
            int w = k < 0 ? (b < 0 ? x : (b*x+y)%q) : (k*x+b*y+z)%q;
            if (count[w] >= 1024) std::exit(2);
            table[w][count[w]++] = h;
        }
        for (int w = 0; w < q; ++w) {
            ++checked;
            largest = std::max(largest,count[w]);
            if (count[w] <= limit || sparse(table[w],count[w])) continue;
            ++again;
            if (!sparse_again(table[w],count[w])) {
                std::cerr << "unresolved " << d << " " << k << " " << b << " " << w << "\n";
                std::exit(3);
            }
        }
    }
    if (checked != q*(q*q+q+1)) std::exit(4);
    std::cout << d << " " << edges.size() << " " << largest << " " << again << std::endl;
}
} // namespace

int main() {
    root[0] = 1;
    for (int i = 1; i < 256; ++i) root[i] = 3*root[i-1]%q;
    if (root[128] != q-1) return 5;
    for (int i = 1; i < q; ++i) {
        for (int j = 1; j < q; ++j) if (i*j%q == 1) inv[i] = j;
        if (!inv[i]) return 6;
    }
    for (int d = 1; d <= 64; d *= 2) verify(d);
}
