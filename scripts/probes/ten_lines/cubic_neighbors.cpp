// Six-hit cubics on sixteen sites. See cubic-neighbors.md.
// c++ -std=c++17 -O3 cubic_neighbors.cpp -o /tmp/cubic_neighbors
#ifdef NDEBUG
#error "Enable assertions for this certificate"
#endif
#include <cstdint>
#include <set>
using F = uint32_t;
using U = uint64_t;
constexpr F p = 998244353;
F mul(F a, F b) { return U(a) * b % p; }
F sub(F a, F b) { return (a + p - b) % p; }
F power(F a, F b) {
  F v = 1;
  for (; b; b >>= 1, a = mul(a, a))
    if (b & 1)
      v = mul(v, a);
  return v;
}

#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V = array<F, 10>;
constexpr int target = 15;
int b[11] = {};
long long num[11] = {};
int mH[11] = {}, mQ[11] = {};
F x[16], L[20][10], I[20][10];
int ext[10], TT;
struct Bucket {
  F symbol;
  int h, q;
};
void prepare() {
  int a = 0, e = 0;
  for (int i = 0; i < 16; i++)
    if (!(TT >> i & 1))
      ext[e++] = i;
  for (int R = TT; R; R = (R - 1) & TT)
    if (__builtin_popcount(R) == 3) {

      for (int j = 0; j < 10; j++) {
        F v = 1;
        for (int k = 0; k < 16; k++)
          if (R >> k & 1)
            v = mul(v, sub(x[ext[j]], x[k]));
        L[a][j] = v;
        I[a][j] = power(v, p - 2);
        assert(mul(v, I[a][j]) == 1);
      }
      a++;
    }
  assert(a == 20 && e == 10);
}
// Zero denotes an unassigned site. Each partial vector is scaled to
// one at its first assigned site. Extend by every one-edge prediction.
void step(const V &v, int s, vector<V> &out) {
  int ix[10], n = 0, H = 0, Q = 0;
  for (int i = 0; i < 10; i++)
    if (v[i])
      ix[n++] = i;
  assert(n + 1 == s);
  // For each root triple, group by the common scalar c.
  struct Group {
    F c;
    int a, t;
  };
  Group gs[200];
  int g = 0;
  for (int a = 0; a < 20; a++) {
    int l = g;
    for (int j = 0; j < n; j++) {
      F c = mul(v[ix[j]], I[a][ix[j]]);
      int u = l;
      while (u < g && gs[u].c != c)
        u++;
      if (u == g)
        gs[g++] = {c, a, 0};
      int t = ++gs[u].t;
      if (t % 3 == 2)
        H++;
      if (t % 3 == 0) {
        H += 2;
        Q++;
      }
    }
  }
  // Bound number of open pairs that can be completed by future sites.
  int need = b[n] - 3 * Q;
  if (need > 0) {
    int h = 0;
    for (int i = 0; i < 10; i++)
      if (!v[i]) {
        int mx = 0;
        int idx[128] = {};
        F pred[101];
        int votes[101] = {}, cnt = 0;
        for (int j = 0; j < g; j++)
          if (gs[j].t % 3 == 2) {
            F val = mul(gs[j].c, L[gs[j].a][i]);
            int k = val & 127;
            while (idx[k] && pred[idx[k]] != val)
              k = (k + 1) & 127;
            if (!idx[k]) {
              idx[k] = ++cnt;
              pred[cnt] = val;
            }
            mx = max(mx, ++votes[idx[k]]);
          }
        h += mx;
        if (h >= need)
          break;
      }
    if (h < need)
      return;
  }
  for (int i = 0; i < 10; i++)
    if (!v[i]) {
      // Aggregate changes in H and Q per predicted symbol. Hash collisions
      // use linear probing with exact comparison of the field elements.
      int idx[512] = {};
      Bucket bs[201];
      int cnt = 0;
      for (int j = 0; j < g; j++) {
        auto [c, a, t] = gs[j];
        F val = mul(c, L[a][i]);
        int k = (U(val) ^ (U(val) >> 13)) & 511;
        while (idx[k] && bs[idx[k]].symbol != val)
          k = (k + 1) & 511;
        if (!idx[k]) {
          idx[k] = ++cnt;
          bs[cnt] = {val, 0, 0};
        }
        auto &h = bs[idx[k]];
        h.h += t % 3;
        if (t % 3 == 2)
          h.q++;
      }
      for (int j = 1; j <= cnt; j++) {
        auto [val, d, q] = bs[j];
        if (H + d < b[s] || target + 2 * (Q + q) < b[s])
          continue;
        mH[s] = max(mH[s], H + d);
        mQ[s] = max(mQ[s], Q + q);
        V w = v;
        w[i] = val;
        if (i < ix[0]) {
          F inv = power(val, p - 2);
          w[i] = 1;
          for (int k = 0; k < n; k++)
            w[ix[k]] = mul(w[ix[k]], inv);
        }
        out.push_back(w);
      }
    }
}
bool rep(int m) {
  for (int a = 1; a < 16; a += 2)
    for (int h = 0; h < 16; h++) {
      int t = 0;
      for (int i = 0; i < 16; i++)
        if (m >> i & 1)
          t |= 1 << ((a * i + h) & 15);
      if (t < m)
        return false;
    }
  return true;
}

// Check the bounds on multiplicities above two for this anchor.
void capacities() {
  int incident[10] = {}, excess = 0, four = 0;
  for (int i = 0; i < 10; i++)
    for (int j = 0; j < i; j++) {
      map<F, int> counts;
      int cap = 0;
      for (int a = 0; a < 20; a++)
        cap = max(cap, ++counts[mul(L[a][j], I[a][i])]);
      int extra = max(0, cap - 2);
      incident[i] += extra;
      incident[j] += extra;
      excess += extra;
      four += cap >= 4;
    }
  assert(excess <= 5 && four <= 1);
  for (int degree : incident)
    assert(degree <= 2);
}

// If two end blocks obstruct connected deletion then t,r count their
// non-boundary vertices. Check both lower bounds on the edge count.
void deletion() {
  for (int s = 3; s <= 10; s++)
    for (int e = b[s]; e <= 45; e++) {
      int min_degree = 2 * e / s;
      if (s == 10)
        min_degree -= min_degree % 2;
      assert(e - min_degree >= b[s - 1]);
      int D = e - b[s - 1] + 1;
      if (s == 10)
        D += D % 2;
      for (int t = 1; 2 * t < s; t++)
        for (int r = t; t + r < s; r++) {
          if (D > 2 * t + 2)
            continue;
          if (e < (t * D + 2) / 2 + (r * D + 2) / 2)
            continue;
          int excess = min({5, (t == 1 ? 0 : t) + (r == 1 ? 0 : r),
                            1 + t * (t - 1) / 2 + r * (r - 1) / 2});
          assert(e < t * (D - t + 1) + r * (D - r + 1) - excess);
        }
    }
}

// A component at threshold has at most mQ[s] whole triangles.
// Below threshold it has at most floor((b[s]-1)/3).
void disconnected() {
  int best[11] = {};
  for (int s = 1; s <= 10; s++)
    for (int t = 1; t <= min(9, s); t++) {
      int bound = t < 3 ? 0 : max(mQ[t], (b[t] - 1) / 3);
      best[s] = max(best[s], best[s - t] + bound);
    }
  cout << "disconnected maximum " << best[10] << endl;
  assert(best[10] == 12);
}

// Lagrange interpolation on every four-set. A mask of four or more
// hits already determines the polynomial uniquely.
void recount(const V &v) {
  assert(TT == 5397);
  F y[16] = {};
  for (int i = 0; i < 10; i++)
    y[ext[i]] = v[i];
  set<int> masks;
  for (int m = 1; m < 65536; m++)
    if (__builtin_popcount(m) == 4) {
      int sites[4], n = 0;
      for (int i = 0; i < 16; i++)
        if (m >> i & 1)
          sites[n++] = i;
      F coeff[4];
      for (int i = 0; i < 4; i++) {
        F den = 1;
        for (int j = 0; j < 4; j++)
          if (j != i)
            den = mul(den, sub(x[sites[i]], x[sites[j]]));
        coeff[i] = mul(y[sites[i]], power(den, p - 2));
      }
      int hits = 0;
      for (int k = 0; k < 16; k++) {
        F val = 0;
        for (int i = 0; i < 4; i++) {
          F term = coeff[i];
          for (int j = 0; j < 4; j++)
            if (i != j)
              term = mul(term, sub(x[k], x[sites[j]]));
          val = (val + term) % p;
        }
        if (val == y[k])
          hits |= 1 << k;
      }
      assert((hits & m) == m && __builtin_popcount(hits) <= 6);
      if (__builtin_popcount(hits) == 6)
        masks.insert(hits);
    }
  array<int, 7> profile = {};
  for (int hits : masks)
    profile[__builtin_popcount(hits & TT)]++;
  constexpr array<int, 7> expected = {2, 0, 2, 16, 0, 0, 1};
  assert(masks.size() == 21 && profile == expected);
  cout << "anchor " << TT << " list " << masks.size() << " symbols";
  for (F value : v)
    cout << " " << value;
  cout << endl;
}

int main(int argc, char** argv) {
  (void)argv;
  if (argc != 1) {
    std::cerr << "usage: cubic_neighbors (no arguments)\n";
    return 2;
  }
  for (F d = 2; d * d <= p; d++)
    assert(p % d);
  b[10] = 3 * target;
  for (int i = 10; i >= 3; i--)
    b[i - 1] = b[i] - (i == 10 ? 2 * (b[i] / i) : 2 * b[i] / i);
  deletion();
  F z = power(3, (p - 1) / 16);
  assert(power(z, 8) == p - 1);
  for (int j = 0; j < 16; j++)
    x[j] = power(z, j);
  int n = 0;
  for (TT = 1; TT < 65536; TT++)
    if (__builtin_popcount(TT) == 6 && rep(TT)) {
      n++;
      prepare();
      capacities();
      vector<V> curr(10);
      for (int i = 0; i < 10; i++)
        curr[i][i] = 1;
      for (int s = 2; s <= 10 && !curr.empty(); s++) {
        vector<V> next;
        for (const auto &v : curr)
          step(v, s, next);
        sort(next.begin(), next.end());
        next.erase(unique(next.begin(), next.end()), next.end());
        num[s] += next.size();
        curr.swap(next);
        if (s == 10)
          for (const auto &v : curr)
            recount(v);
      }
    }
  cout << n << " anchors" << endl;
  assert(n == 84 && num[10] == 4);
  cout << "size threshold assignments H Q" << endl;
  for (int i = 2; i <= 10; i++)
    cout << i << " " << b[i] << " " << num[i] << " " << mH[i] << " " << mQ[i]
         << endl;
  disconnected();
}
