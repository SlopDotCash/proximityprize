// Swarm 2026-12-16, lane 24: exact Schnorr-Euchner enumeration of a lattice ball.
//
// Input file: d, then d basis vectors (rows) of length d, integers (a BKZ-reduced basis
// written by s16_l24_band_census.gp).  Argument: squared radius R2 (integer).
// Enumerates EVERY nonzero lattice vector v (up to sign) with ||v||^2 <= R2 and reports
//   count   number of such vectors up to sign
//   lam     least squared length found (or -1)
//   wt      least weight of a vector with entries in {-1,0,1} (or -1)
//   e2      least squared length of a vector with entries in {-2..2} (or -1)
// Floating point (long double) is used only to steer the search; every reported vector is
// re-checked in exact integer arithmetic, and the search radius is inflated by 1e-6 relative
// to cover rounding, so no vector of squared length <= R2 is missed while the GSO error stays
// far below that slack (basis entries are small after BKZ).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
using namespace std;
typedef long double ld;

int d;
vector<vector<long long>> b;
vector<vector<ld>> mu;
vector<ld> Bs;
ld R2f;
long long R2;
vector<long long> x;
vector<ld> cen;
long long cnt = 0, lam = -1, wt = -1, e2 = -1;
unsigned long long nodes = 0;

void leaf() {
  // exact vector
  long long s = 0, mx = 0;
  vector<long long> v(d, 0);
  for (int i = 0; i < d; i++) if (x[i]) for (int j = 0; j < d; j++) v[j] += x[i] * b[i][j];
  for (int j = 0; j < d; j++) { s += v[j] * v[j]; long long a = llabs(v[j]); if (a > mx) mx = a; }
  if (s == 0 || s > R2) return;
  cnt++;
  if (lam < 0 || s < lam) lam = s;
  if (mx <= 1 && (wt < 0 || s < wt)) wt = s;
  if (mx <= 2 && (e2 < 0 || s < e2)) e2 = s;
}

// level k, partial squared length above k, whether all x_j (j > k) are zero
void rec(int k, ld part, bool allzero) {
  nodes++;
  ld c = 0;
  for (int j = k + 1; j < d; j++) if (x[j]) c -= (ld)x[j] * mu[j][k];
  cen[k] = c;
  long long r = llroundl(c);
  // upward from r
  for (long long xi = r;; xi++) {
    ld y = (ld)xi - c;
    ld nd = part + y * y * Bs[k];
    if (nd > R2f) break;
    if (allzero && xi < 0) continue;
    x[k] = xi;
    if (k == 0) { if (!(allzero && xi == 0)) leaf(); }
    else rec(k - 1, nd, allzero && xi == 0);
  }
  for (long long xi = r - 1;; xi--) {
    if (allzero && xi < 0) break;
    ld y = (ld)xi - c;
    ld nd = part + y * y * Bs[k];
    if (nd > R2f) break;
    x[k] = xi;
    if (k == 0) { if (!(allzero && xi == 0)) leaf(); }
    else rec(k - 1, nd, allzero && xi == 0);
  }
  x[k] = 0;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: enum basisfile R2\n"); return 2; }
  FILE* f = fopen(argv[1], "r");
  if (!f || fscanf(f, "%d", &d) != 1) return 2;
  b.assign(d, vector<long long>(d));
  for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) if (fscanf(f, "%lld", &b[i][j]) != 1) return 2;
  fclose(f);
  R2 = atoll(argv[2]);
  R2f = (ld)R2 * (1 + 1e-6L);
  // Gram-Schmidt
  mu.assign(d, vector<ld>(d, 0));
  Bs.assign(d, 0);
  vector<vector<ld>> bs(d, vector<ld>(d));
  for (int i = 0; i < d; i++) {
    for (int j = 0; j < d; j++) bs[i][j] = (ld)b[i][j];
    for (int k = 0; k < i; k++) {
      ld dot = 0;
      for (int j = 0; j < d; j++) dot += (ld)b[i][j] * bs[k][j];
      mu[i][k] = dot / Bs[k];
      for (int j = 0; j < d; j++) bs[i][j] -= mu[i][k] * bs[k][j];
    }
    ld s = 0;
    for (int j = 0; j < d; j++) s += bs[i][j] * bs[i][j];
    Bs[i] = s;
  }
  x.assign(d, 0);
  cen.assign(d, 0);
  rec(d - 1, 0, true);
  printf("%lld %lld %lld %lld %llu\n", cnt, lam, wt, e2, nodes);
  return 0;
}
