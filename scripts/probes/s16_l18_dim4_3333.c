/* Lane 18: dimension four, list size three, pattern (3,3,3,3), on mu_n (C twin of
 * s16_l18_dim4_3333.py, fast enough for n = 32).
 *
 * Four 3-subsets J_1..J_4 of mu_n, pairwise disjoint: the monic split cubics
 * prod_{x in J_i}(X - x) are linearly dependent iff the vectors (1, e1, e2, e3)(J_i) are, i.e.
 * det = 0.  Exactness: det lies in Z[zeta_n], each conjugate has modulus <= 216, so
 * |N(det)| <= 216^(n/2) < 2^124 for n = 32; vanishing modulo a degree-one prime above each of
 * five distinct 31-bit primes forces |N(det)| >= 2^154 unless det = 0.
 *
 * usage: s16_l18_dim4_3333 N [marked] [out-file]
 *   marked: only quadruples with zeta^0 in one of the sets (counts are 12/n of the full counts).
 * Output (stdout): counts by class; (out-file): one line per quadruple outside the
 * common-product class: masks of the four sets, class, symmetric flag.
 *
 * Classes (as in the Python twin): 'dep' = three of the four cubics already dependent;
 * otherwise the support of (alpha, beta, gamma, delta) in alpha e1 + beta e2 + gamma e3 = delta
 * of the common hyperplane: 'cd' (gamma e3 = delta: all four products equal), 'ab'
 * (alpha e1 + beta e2 = 0), 'abcd' (all nonzero), or other supports.
 * symmetric = preserved by a nontrivial x -> +-x + c (exponents mod n).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NP 5
typedef int64_t i64;
typedef uint64_t u64;
static int n;
static i64 PR[NP];
static int NS;
static uint64_t *mask;
static int (*sub)[3];
static i64 (*V)[NP][4];

static i64 pw(i64 b, i64 e, i64 p) { i64 r = 1; b %= p; if (b < 0) b += p;
  while (e) { if (e & 1) r = (__int128)r * b % p; b = (__int128)b * b % p; e >>= 1; } return r; }
static int isprime(i64 m) { if (m < 2) return 0; for (i64 i = 2; i * i <= m; i++) if (m % i == 0) return 0; return 1; }
static i64 md(i64 a, i64 p) { a %= p; return a < 0 ? a + p : a; }

static i64 det3(i64 a[3][3], i64 p) {
  __int128 d = (__int128)a[0][0] * md((__int128)a[1][1] * a[2][2] % p - (__int128)a[1][2] * a[2][1] % p, p)
             - (__int128)a[0][1] * md((__int128)a[1][0] * a[2][2] % p - (__int128)a[1][2] * a[2][0] % p, p)
             + (__int128)a[0][2] * md((__int128)a[1][0] * a[2][1] % p - (__int128)a[1][1] * a[2][0] % p, p);
  return md((i64)(d % p), p);
}
/* det of rows V[t0..t3] mod prime q */
static i64 det4(int q, const int *t) {
  i64 p = PR[q]; i64 s = 0;
  for (int c = 0; c < 4; c++) {
    i64 m[3][3];
    for (int r = 1; r < 4; r++) { int cc = 0; for (int k = 0; k < 4; k++) if (k != c) m[r - 1][cc++] = V[t[r]][q][k]; }
    i64 d = det3(m, p);
    i64 term = (__int128)V[t[0]][q][c] * d % p;
    s = (c & 1) ? md(s - term, p) : md(s + term, p);
  }
  return s;
}
/* normal (c0..c3) of the hyperplane through three rows: c0*1 + c1 e1 + c2 e2 + c3 e3 = 0 */
static void normal3(int q, const int *t, i64 *c) {
  i64 p = PR[q];
  for (int col = 0; col < 4; col++) {
    i64 m[3][3];
    for (int r = 0; r < 3; r++) { int cc = 0; for (int k = 0; k < 4; k++) if (k != col) m[r][cc++] = V[t[r]][q][k]; }
    i64 d = det3(m, p);
    c[col] = (col & 1) ? md(-d, p) : d;
  }
}
static uint64_t imgmask(uint64_t m, int eps, int c) {
  uint64_t r = 0;
  for (int x = 0; x < n; x++) if (m >> x & 1) { int y = ((eps * x + c) % n + n) % n; r |= 1ULL << y; }
  return r;
}
static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }

typedef struct { i64 key; int k; } KE;
static int cmpke(const void *a, const void *b) { const KE *x = a, *y = b;
  if (x->key != y->key) return x->key < y->key ? -1 : 1; return x->k - y->k; }

int main(int argc, char **argv) {
  n = atoi(argv[1]);
  int marked = argc > 2 && !strcmp(argv[2], "marked");
  FILE *out = argc > 3 ? fopen(argv[3], "w") : NULL;
  /* primes p = 1 mod n below 2^31 */
  i64 p = (1LL << 31) - ((1LL << 31) % n) + 1; int np = 0;
  while (np < NP) { p -= n; if (isprime(p)) PR[np++] = p; }
  NS = n * (n - 1) * (n - 2) / 6;
  mask = malloc(NS * sizeof *mask); sub = malloc(NS * sizeof *sub); V = malloc(NS * sizeof *V);
  int t = 0;
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) {
    sub[t][0] = a; sub[t][1] = b; sub[t][2] = c; mask[t] = (1ULL << a) | (1ULL << b) | (1ULL << c); t++; }
  for (int q = 0; q < NP; q++) {
    i64 pq = PR[q], g = 2, z;
    for (;; g++) { z = pw(g, (pq - 1) / n, pq); if (pw(z, n / 2, pq) == pq - 1) break; }
    i64 mu[64]; for (int i = 0; i < n; i++) mu[i] = pw(z, i, pq);
    for (int s = 0; s < NS; s++) {
      i64 x = mu[sub[s][0]], y = mu[sub[s][1]], w = mu[sub[s][2]];
      V[s][q][0] = 1; V[s][q][1] = (x + y + w) % pq;
      V[s][q][2] = ((__int128)x * y % pq + (__int128)x * w % pq + (__int128)y * w % pq) % pq;
      V[s][q][3] = (__int128)x * y % pq * w % pq;
    }
  }
  i64 p0 = PR[0];
  KE *ke = malloc(NS * sizeof *ke); int *dep = malloc(NS * sizeof *dep); int *cand = malloc(NS * sizeof *cand);
  long long total = 0, nsym = 0, ndep = 0, filt_fail = 0;
  long long cls[16] = {0}, clsym[16] = {0}; /* index = support bits a=8 b=4 c=2 d=1 */
  for (int i = 0; i < NS; i++) {
    if (marked && !(mask[i] & 1)) continue;
    for (int j = marked ? 0 : i + 1; j < NS; j++) {
      if (j == i || (mask[i] & mask[j])) continue;
      /* pencil of functionals vanishing on V[i], V[j] (mod p0): f_s(x) = det(V_i, V_j, e_s, x) */
      i64 *vi = V[i][0], *vj = V[j][0];
      int s1 = -1, s2 = -1;
      for (int a = 0; a < 4 && s1 < 0; a++) for (int b = a + 1; b < 4; b++) {
        int c_ = -1, d_ = -1; for (int k = 0; k < 4; k++) if (k != a && k != b) { if (c_ < 0) c_ = k; else d_ = k; }
        i64 mnr = md((__int128)vi[c_] * vj[d_] % p0 - (__int128)vi[d_] * vj[c_] % p0, p0);
        if (mnr) { s1 = a; s2 = b; break; }
      }
      if (s1 < 0) continue;
      /* f_s(x) = sum_k x_k * cof(s,k) where cof = det of (vi, vj, e_s, e_k) */
      i64 f[2][4];
      for (int w = 0; w < 2; w++) { int s = w ? s2 : s1;
        for (int k = 0; k < 4; k++) {
          if (k == s) { f[w][k] = 0; continue; }
          i64 M[4][4] = {{0}};
          for (int c_ = 0; c_ < 4; c_++) { M[0][c_] = vi[c_]; M[1][c_] = vj[c_]; }
          M[2][s] = 1; M[3][k] = 1;
          /* det via expansion along rows 2,3: sign * 2x2 minor of rows 0,1 on remaining columns */
          int c_ = -1, d_ = -1; for (int u = 0; u < 4; u++) if (u != s && u != k) { if (c_ < 0) c_ = u; else d_ = u; }
          i64 mnr = md((__int128)vi[c_] * vj[d_] % p0 - (__int128)vi[d_] * vj[c_] % p0, p0);
          /* sign of permutation (c_, d_, s, k) */
          int perm[4] = {c_, d_, s, k}, sg = 1;
          for (int u = 0; u < 4; u++) for (int v = u + 1; v < 4; v++) if (perm[u] > perm[v]) sg = -sg;
          f[w][k] = sg > 0 ? mnr : md(-mnr, p0);
        } }
      int nc = 0, nk = 0;
      for (int k = j + 1; k < NS; k++) {
        if (k == i || (mask[k] & (mask[i] | mask[j]))) continue;
        i64 A = 0, B = 0;
        for (int u = 0; u < 4; u++) { A = (A + (__int128)f[0][u] * V[k][0][u]) % p0; B = (B + (__int128)f[1][u] * V[k][0][u]) % p0; }
        cand[nc] = k; dep[nc] = 0;
        if (A == 0 && B == 0) { dep[nc] = 1; }
        else { ke[nk].key = B == 0 ? p0 : (i64)((__int128)A * pw(B, p0 - 2, p0) % p0); ke[nk].k = nc; nk++; }
        nc++;
      }
      if (nc < 2) continue;
      qsort(ke, nk, sizeof *ke, cmpke);
      /* candidate pairs: same key, or one of them dependent */
      for (int pass = 0; pass < 2; pass++) {
        int lo = 0;
        while (pass == 0 ? lo < nk : lo < nc) {
          int hi; int kk, ll;
          if (pass == 0) { hi = lo; while (hi < nk && ke[hi].key == ke[lo].key) hi++; }
          else { if (!dep[lo]) { lo++; continue; } hi = lo + 1; }
          for (int x = lo; x < hi; x++) {
            int ystart = pass == 0 ? x + 1 : 0, yend = pass == 0 ? hi : nc;
            for (int y = ystart; y < yend; y++) {
              if (pass == 0) { kk = cand[ke[x].k]; ll = cand[ke[y].k]; }
              else { if (y == x) continue; if (dep[y] && y < x) continue; kk = cand[x]; ll = cand[y]; }
              if (mask[kk] & mask[ll]) continue;
              int q4[4] = {i, j, kk < ll ? kk : ll, kk < ll ? ll : kk};
              int ok = 1;
              for (int q = 0; q < NP && ok; q++) if (det4(q, q4)) ok = 0;
              if (!ok) { filt_fail++; continue; }
              total++;
              /* dependent triple? */
              int isdep = 0;
              for (int drop = 0; drop < 4 && !isdep; drop++) {
                int t3[3], c3 = 0; for (int u = 0; u < 4; u++) if (u != drop) t3[c3++] = q4[u];
                int allz = 1;
                for (int q = 0; q < NP && allz; q++) { i64 c[4]; normal3(q, t3, c); if (c[0] || c[1] || c[2] || c[3]) allz = 0; }
                if (allz) isdep = 1;
              }
              /* symmetry */
              uint64_t cm[4]; for (int u = 0; u < 4; u++) cm[u] = mask[q4[u]];
              qsort(cm, 4, sizeof *cm, cmpu);
              int sym = 0;
              for (int eps = -1; eps <= 1 && !sym; eps += 2) for (int c = 0; c < n && !sym; c++) {
                if (eps == 1 && c == 0) continue;
                uint64_t im[4]; for (int u = 0; u < 4; u++) im[u] = imgmask(cm[u], eps, c);
                qsort(im, 4, sizeof *im, cmpu);
                if (!memcmp(im, cm, sizeof im)) sym = 1;
              }
              if (sym) nsym++;
              int supp = 0;
              if (isdep) { ndep++; supp = -1; }
              else {
                /* hyperplane alpha e1 + beta e2 + gamma e3 = delta: (alpha, beta, gamma, delta) = (c1, c2, c3, -c0) */
                int nz[4] = {0, 0, 0, 0};
                for (int q = 0; q < NP; q++) { i64 c[4]; normal3(q, q4, c);
                  if (c[1]) nz[0] = 1; if (c[2]) nz[1] = 1; if (c[3]) nz[2] = 1; if (c[0]) nz[3] = 1; }
                supp = nz[0] * 8 + nz[1] * 4 + nz[2] * 2 + nz[3];
                cls[supp]++; if (sym) clsym[supp]++;
              }
              if (out && supp != 3)
                fprintf(out, "%llx %llx %llx %llx %d %d\n", (unsigned long long)mask[q4[0]], (unsigned long long)mask[q4[1]],
                        (unsigned long long)mask[q4[2]], (unsigned long long)mask[q4[3]], supp, sym);
            }
          }
          lo = hi;
        }
      }
    }
  }
  printf("n = %d%s: primes", n, marked ? " (marked: one set contains zeta^0; counts are 12/n of all)" : "");
  for (int q = 0; q < NP; q++) printf(" %lld", (long long)PR[q]); printf("\n");
  printf("quadruples of pairwise disjoint 3-subsets with linearly dependent cubics: %lld (filter false positives removed: %lld)\n", total, filt_fail);
  printf("  with a dihedral symmetry (all classes): %lld\n", nsym);
  printf("  containing three dependent cubics: %lld\n", ndep);
  const char *nm = "abcd";
  for (int s = 1; s < 16; s++) if (cls[s]) {
    char lab[5]; int L = 0; for (int b = 0; b < 4; b++) if (s >> (3 - b) & 1) lab[L++] = nm[b]; lab[L] = 0;
    printf("  support %-4s: %lld quadruples, %lld with a dihedral symmetry\n", lab, cls[s], clsym[s]);
  }
  if (out) fclose(out);
  return 0;
}
