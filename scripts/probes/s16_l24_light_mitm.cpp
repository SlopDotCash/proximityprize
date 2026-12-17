// Swarm 2026-12-16, lane 24: exact count of LIGHT ternary accidents by meet in the middle.
//
// For n = 2^a, h = n/2, p = 1 mod n, g of order n (least a >= 2 with a^((p-1)/n) of order n),
// and z >= 1, count the nonzero c in {-1,0,1}^h of weight w (w = 1..wmax) with
//     sum_j c_j g^((2i+1) j) = 0 in F_p   for i = 0..z-1,
// i.e. the ternary elements of weight w of the ideal A_z (see s16_l24_band_census.gp).
// Method: every weight-w vector splits as A + B, A a signed a-subset (a = floor(w/2)) and B a
// signed (w-a)-subset with disjoint supports, in exactly binom(w, a) ways.  A table of all
// signed a-subsets keyed by the first syndrome coordinate is matched against all signed
// b-subsets; candidates are verified on every coordinate and on disjointness.  The count is
// exact.  Output per w: vectors (both signs) and orbits (vectors / n; the ideal is stable under
// multiplication by zeta, whose orbits on nonzero vectors have size n).
//
// usage: s16_l24_light_mitm n p z wmax
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;

u64 P;
u64 mulm(u64 a, u64 b) { return (u64)((u128)a * b % P); }
u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }

int n, h, z, wmax, zk;  // zk = number of syndrome coordinates packed into the 64-bit key
vector<vector<u64>> V;  // V[i][j] = g^((2i+1) j)

struct Ent { u64 key; u64 code; };  // code: up to 4 positions (8 bits each) + 4 sign bits

// enumerate signed k-subsets of {0..h-1}; callback(pos[], sgn[])
template <class F> void subsets(int k, F f) {
  vector<int> pos(k);
  if (k == 0) return;
  for (int i = 0; i < k; i++) pos[i] = i;
  while (true) {
    for (int s = 0; s < (1 << k); s++) f(pos, s);
    int i = k - 1;
    while (i >= 0 && pos[i] == h - k + i) i--;
    if (i < 0) break;
    pos[i]++;
    for (int j = i + 1; j < k; j++) pos[j] = pos[j - 1] + 1;
  }
}

u64 synd(int coord, const vector<int>& pos, int s) {
  u64 acc = 0;
  for (size_t t = 0; t < pos.size(); t++) {
    u64 v = V[coord][pos[t]];
    if (s >> t & 1) acc = (acc + P - v) % P; else acc = (acc + v) % P;
  }
  return acc;
}

u64 keyof(const vector<int>& pos, int s, bool neg) {
  u64 k = 0;
  for (int i = zk - 1; i >= 0; i--) { u64 v = synd(i, pos, s); if (neg && v) v = P - v; k = k * P + v; }
  return k;
}

double binom(int a, int b) { double r = 1; for (int i = 0; i < b; i++) r = r * (a - i) / (i + 1); return r; }

int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage: n p z wmax\n"); return 2; }
  n = atoi(argv[1]); P = strtoull(argv[2], 0, 10); z = atoi(argv[3]); wmax = atoi(argv[4]);
  h = n / 2;
  if ((P - 1) % n) { fprintf(stderr, "p != 1 mod n\n"); return 2; }
  u64 g = 0;
  for (u64 a = 2;; a++) { g = powm(a, (P - 1) / n); if (powm(g, h) == P - 1) break; }
  zk = 1;
  { long double lim = 9.0e18L, acc = (long double)P; while (zk < z && acc * (long double)P < lim) { acc *= (long double)P; zk++; } }
  V.assign(z, vector<u64>(h));
  for (int i = 0; i < z; i++) { u64 base = powm(g, 2 * i + 1); u64 cur = 1; for (int j = 0; j < h; j++) { V[i][j] = cur; cur = mulm(cur, base); } }
  for (int w = 1; w <= wmax; w++) {
    int a = w / 2, b = w - a;
    vector<Ent> T;
    if (a > 0) {
      T.reserve((size_t)binom(h, a) << a);
      subsets(a, [&](const vector<int>& pos, int s) {
        u64 code = 0;
        for (int t = 0; t < a; t++) code |= (u64)pos[t] << (8 * t);
        code |= (u64)s << 56;
        T.push_back({keyof(pos, s, false), code});
      });
      sort(T.begin(), T.end(), [](const Ent& x, const Ent& y) { return x.key < y.key; });
    }
    long double pairs = 0;
    vector<int> apos(a);
    subsets(b, [&](const vector<int>& pos, int s) {
      u64 tgt = keyof(pos, s, true);
      if (a == 0) {  // weight 1: c = +-x^j, never zero
        return;
      }
      auto it = lower_bound(T.begin(), T.end(), tgt, [](const Ent& e, u64 k) { return e.key < k; });
      for (; it != T.end() && it->key == tgt; ++it) {
        u64 code = it->code; int sa = (int)(code >> 56);
        bool ok = true;
        for (int t = 0; t < a && ok; t++) { apos[t] = (int)((code >> (8 * t)) & 255); for (int q : pos) if (q == apos[t]) ok = false; }
        if (!ok) continue;
        for (int i = zk; i < z && ok; i++) if ((synd(i, apos, sa) + synd(i, pos, s)) % P) ok = false;
        if (ok) pairs += 1;
      }
    });
    long double vecs = pairs / binom(w, a);
    double expv = binom(h, w) * (double)(1ULL << w);
    for (int i = 0; i < z; i++) expv /= (double)P;
    printf("n=%d p=%llu z=%d w=%d vectors=%.0Lf orbits=%.3Lf expected_vectors=%.4g\n", n, P, z, w, vecs, vecs / n, expv);
    fflush(stdout);
  }
  return 0;
}
