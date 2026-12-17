// Interpolate the two adjacent integer Smith bounds for each residual shape.
// See docs/research/proximity-gap/mca-small-surfaces.md, section 2.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
using I = __int128;
using L = long long;
constexpr int H = 28000, V = 436, W = 158, M = 36, Q = 480, A = 731470000,
              D = (1 << 29) - 1, n = 1 << 30;
// A histogram entry is affine in the subtracted scalar height.
struct Pair {
  L h = 0, c = 0;
  void add(Pair p) {
    h += p.h;
    c += p.c;
  }
  L eval(int x) const { return c - x * h; }
};
struct Table {
  Pair N[V + 1], J[V + 1], R[Q + 1];
  void make(int w, int a) {
    for (int l = 0; l <= a; l++)
      for (int j = 0; 2 * j + 3 * l <= w; j++)
        for (int i = 0; i + 2 * j + 3 * l <= w; i++) {
          int e = w - i - 2 * j - 3 * l, f = a - l, x = i + j + l;
          int g = min({3 * e, 2 * e + f, e + i + j, e + i + f,
                       (6 * e + 3 * i) / 4, (4 * e + 2 * i + f) / 3});
          for (int s = 0; s < Q; s++) {
            int t = x + s, b = s + min({3 * s, 2 * s + f, g});
            if (t <= V) {
              N[t].add({1, H + 1 - t});
              J[t].add({t, t * (H + 1 - t)});
            }
            if (b < Q)
              R[b + 1].add({1, H + 1 - t});
          }
        }
    for (int t = 1; t <= V; t++) {
      N[t].add(N[t - 1]);
      J[t].add(J[t - 1]);
    }
    // Double summation forms the positive-part sum R(q) at all orders q.
    for (int pass = 0; pass < 2; pass++)
      for (int t = 1; t <= Q; t++)
        R[t].add(R[t - 1]);
  }
};
Table full;
L checks = 0;
int main() {
  full.make(W, M);
  printf("N,J,R(480) %lld %lld %lld\n", full.N[V].c, full.J[V].c, full.R[Q].c);
  for (int w = 5; w <= 8; w++)
    for (int l = 1; 3 * l <= w; l++) {
      Table sub;
      sub.make(W - w, M - l);
      L least = 1LL << 61;
      int wh = 0, wd = 0, wg = 0, wq = 0, maxg = 0;
      for (int d = (w + 2) / 3; d <= 28; d++) {
        int q0 = 0;
        for (int h = d; h <= 1350; h++) {
          L P = sub.N[V - d].eval(h), B = full.N[V].c - P,
            J = full.J[V].c - sub.J[V - d].eval(h);
          assert(P > 0 && B > 0);
          auto margin = [&](int q, int &arg) {
            // At fixed g the interpolated order is t + r/B.
            // Multiply through by B before comparing the local losses.
            I mx = 0;
            for (int g = 0; g * P < B * q; g++) {
              int t = q - (g * P + B - 1) / B;
              L r = (q - t) * B - g * P;
              assert(0 <= r && r < B && t >= 0 && t <= Q);
              auto Lq = [&](int y) {
                return full.R[y].c - sub.R[max(0, y - g)].eval(h);
              };
              assert(Lq(t) >= 0 && (!r || (t < Q && Lq(t + 1) >= 0)));
              I loc = I(Lq(t)) * (B - r);
              if (r)
                loc += I(Lq(t + 1)) * r;
              if (loc > mx) {
                mx = loc;
                arg = g;
              }
              maxg = max(maxg, g);
            }
            I lhs = I(B) * q * A - I(P) * (A - D) - I(D) * J;
            I val = lhs - (mx * n + B - 1) / B;
            assert(val / B > -(I(1) << 61) && val / B < (I(1) << 61));
            return L(val / B);
          };
          int g = 0;
          if (h == d || margin(q0, g) <= 0) {
            L best = -(1LL << 61);
            for (int q = 300; q <= Q; q++) {
              L v = margin(q, g);
              if (v > best) {
                best = v;
                q0 = q;
              }
            }
          }
          L b = margin(q0, g);
          if (b <= 0) {
            printf("FAIL %d %d %d %d %d %d %lld\n", w, l, d, h, q0, g, b);
            return 1;
          }
          if (b < least) {
            least = b;
            wh = h;
            wd = d;
            wq = q0;
            wg = g;
          }
          checks++;
        }
      }
      printf("w,l,min,h,d,q0,g,maxg %d %d %lld %d %d %d %d %d\n", w, l, least,
             wh, wd, wq, wg, maxg);
    }
  assert(checks == 247108);
  printf("verified %lld\n", checks);
}
