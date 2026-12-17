// Root join for probe_two_fibre_limit.py. The driver streams native-endian
// unsigned integers. Both multiplicities and dot products use 64-bit sums.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using ll = int64_t;
struct Entry {
  int idx, r;
  uint32_t v;
};
struct Tab {
  int m;
  ll sq = 0;
  vector<Entry> row;
};
int value[4 * 4 * 69 * 128][3];
int main() {
  vector<Tab> tabs;
  ll labels = 0;
  uint32_t header[2];
  while (cin.read((char *)header, 8)) {
    Tab t{};
    t.m = header[0];
    labels += t.m;
    for (int i = 0; i < (int)header[1]; i++) {
      unsigned char a[6];
      uint32_t n;
      cin.read((char *)a, 6);
      cin.read((char *)&n, 4);
      assert(cin && n > 0 && n < 65536);
      auto [u, v, s, r, e, b] = a;
      assert(u >= 2 && u <= 3 && v >= 2 && v <= 3 && s <= 68 && r <= 2 &&
             e < 64 && b <= 1);
      t.row.push_back({((u * 4 + v) * 69 + s) * 128 + 2 * e + b, r, n});
      t.sq += (ll)n * n;
    }
    assert(t.sq > 0 && t.sq <= 6549520);
    tabs.push_back(std::move(t));
  }
  assert(cin.eof() && cin.gcount() == 0 && labels == 33037);
  sort(tabs.begin(), tabs.end(),
       [](const Tab &a, const Tab &b) { return a.sq > b.sq; });

  for (int phase : {0, 2, 4, 8, 16, 32, 64}) {
    const ll lo = 130000;
    map<ll, ll, greater<ll>> hist;

    // A specified difference and sign match rows injectively. Cauchy--Schwarz
    // allows skipping every remaining table when the norm product is too small.
    for (auto &x : tabs) {
      if (x.sq * tabs[0].sq < lo * lo)
        break;
      for (auto [idx, r, n] : x.row) {
        assert(value[idx][r] == 0);
        value[idx][r] = n;
      }
      for (auto &y : tabs) {
        if (x.sq * y.sq < lo * lo)
          break;

        ll total[5][2] = {};
        for (auto [idx, r, n] : y.row) {
          int e = idx % 128 / 2, bit = idx % 2, s = (idx / 128) % 69,
              uv = idx / (128 * 69);
          int a = 3 - uv / 4, b = 3 - uv % 4;
          int t = 68 - s - a - b;
          if (t < 0)
            continue;
          // Solve for the left half phase from the right phase and root bits.
          int left = ((a - b) * 16 + 3 * e - phase / 2 + 128) % 64;
          int j = (uv * 69 + t) * 128 + 2 * left;
          for (int q = 0; q <= 2; q++)
            for (int sign = 0; sign <= 1; sign++) {
              int h = (sign + bit + b + q) & 1;
              total[2 + q - r][sign] += (ll)value[j + h][q] * n;
            }
        }
        for (int i = 0; i <= 4; i++)
          for (auto cnt : total[i])
            if (cnt >= lo) {
              hist[cnt] += (ll)x.m * y.m;
            }
      }
      for (auto [idx, r, n] : x.row)
        value[idx][r] = 0;
    }
    for (auto [mass, copies] : hist)
      cout << phase << " " << mass << " " << copies << "\n";
  }
  return !cout.good();
}
