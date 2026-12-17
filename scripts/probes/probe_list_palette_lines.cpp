// Exact rank-two projection test for list-palette-planes.md, C++17.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int q = 12289;
using Pair = std::array<int,2>;
struct Site { Pair first, second; };
int inv[q], roots[256], u[6][256];
int mod(int x) { return (x%q+q)%q; }
int power(int a, int n) {
    if (!n) return 1;
    int v = power(a*a%q,n/2);
    return n%2 ? a*v%q : v;
}
Pair point(int i, int j, int offset) {
    int s = inv[u[offset][i]*u[offset][j]%q];
    auto coord = [&](int l) { return u[l][i]*u[l][j]%q*s%q; };
    return {coord(offset+1),coord(offset+2)};
}

bool sparse(Pair *ps, int n, int cap) {
    // A line with more than cap hits has a pivot among the first n-cap.
    int votes[q+1] = {};
    for (int i = 0; i < n-cap; ++i) {
        int best = 0, same = 1, used[256], len = 0;
        for (int j = i+1; j < n; ++j) {
            int x = mod(ps[j][0]-ps[i][0]), y = mod(ps[j][1]-ps[i][1]);
            if (!x && !y) { ++same; continue; }
            int dir = x ? y*inv[x]%q : q;
            used[len++] = dir;
            best = std::max(best,++votes[dir]);
        }
        if (best+same > cap) return false;
        for (int j = 0; j < len; ++j) votes[used[j]] = 0;
    }
    return true;
}

void verify(int d) {
    int cap = d == 1 ? 12 : d < 32 ? 13 : d == 32 ? 14 : d == 64 ? 17 : 40;
    for (int t = 0; t < 6; ++t) for (int i = 1; i < 256; ++i) {
        int x = roots[(2*t+1)*i%256], a = roots[(2*t+1)*d%256];
        u[t][i] = mod((a-x)*inv[mod(1-x)]);
    }
    std::vector<Site> pairs;
    for (int i = 1; i < 256; ++i) if (i != d)
        for (int j = i+1; j < 256; ++j) if (j != d && (i+j)%256 != d)
            if (!(d < 64 && i == 2*d && j == 128) && !(d == 128 && j-i == 128))
                pairs.push_back({point(i,j,0),point(i,j,3)});
    if (pairs.size() != (d == 1 ? 32003 : d < 64 ? 32004 : d == 64 ? 32005 : 31878)) std::exit(1);
    int next[32005], repeated = 0, largest = 0;
    for (int k = -1; k < q; ++k) {
        int head[q], count[q] = {};
        std::fill_n(head,q,-1);
        for (int h = 0; h < int(pairs.size()); ++h) {
            auto [x,y] = pairs[h].first;
            int w = k < 0 ? x : (k*x+y)%q;
            next[h] = head[w];
            head[w] = h;
            ++count[w];
        }
        largest = std::max(largest,*std::max_element(count,count+q));
        for (int w = 0; w < q; ++w) if (count[w] > cap) {
            ++repeated;
            Pair ps[256];
            int n = 0;
            for (int h = head[w]; h != -1; h = next[h]) {
                if (n >= 256) std::exit(2);
                ps[n++] = pairs[h].second;
            }
            if (n != count[w] || !sparse(ps,n,cap)) {
                std::cerr << "unresolved " << d << " " << k << " " << w << " " << n << "\n";
                std::exit(3);
            }
        }
    }
    std::cout << d << " " << pairs.size() << " " << largest << " " << repeated << std::endl;
}
} // namespace

int main() {
    int z = power(11,(q-1)/256);
    roots[0] = 1;
    for (int i = 1; i < 256; ++i) roots[i] = z*roots[i-1]%q;
    if (roots[128] != q-1) return 4;
    for (int i = 1; i < q; ++i) {
        inv[i] = power(i,q-2);
        if (i*inv[i]%q != 1) return 5;
    }
    for (int d = 1; d <= 128; d *= 2) verify(d);
}
