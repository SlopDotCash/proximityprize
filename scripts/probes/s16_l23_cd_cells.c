/* s16_l23_cd_cells.c  (swarm 2026-12-16, lane 23)

   Exact bad-label counts of Reed-Solomon syndrome lines, stratified by the
   invariants of the two-row collaborative (Schmidt-Sidorenko-Bossert) decoder.

   Setting.  F = F_p, evaluation points alpha_0..alpha_{n-1}, dimension k,
   r = n-k.  Syndrome space F^r with unscaled Vandermonde columns
   v_x = (1,x,...,x^{r-1}).  W_E = span{v_x : x in E}.  For |E| = h <= r,
       s in W_E  <=>  sum_l lambda_l s_{j+l} = 0  (0 <= j < r-h),
   lambda = coefficients of the locator prod_{x in E}(X-x).

   For a line l = <a,b> in syndrome space and an error count e:
     label of E (|E| = e):  the point [mu:nu] of l with mu a + nu b in W_E,
                            provided l is not contained in W_E.
     labels(l)  = number of distinct such points (projective count; the affine
                  MCA bad-scalar maximum over pairs spanning l is the same
                  number whenever it is <= p, by moving an unused point to
                  infinity).
     heads(l)   = number of E'' with |E''| = t = e+1 and l inside W_{E''}
                  (joint explanations of the pair with t burst errors).
     null(l)    = nullity of the stacked Hankel matrix [H_t(a); H_t(b)]
                  (2(r-t) x (t+1)): the dimension of the solution space of the
                  two-row collaborative key equation at degree t.  The decoder
                  system has a unique solution iff null = 1.

   Modes:
     A  all lines of P^{r-1}(F_p)                       (use for small r)
     B  all lines spanned by two level-e label points   (every line with at
        least two labels is of this form); E1 is restricted to rotation orbit
        representatives when the domain is the subgroup mu_n
     C  all lines inside W_E, |E| = t (pairs with a head at radius t)

   usage: s16_l23_cd_cells p n k e mode dom [part nparts]
     dom = "mu"  (subgroup of order n)  or  "ap" (points 1..n)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXR 16
#define MAXS 20000
static int p, n, k, r, e, t;
static int alpha[64];
static int *inv;
static int is_mu = 0;

static inline int mulm(int a, int b) { return (int)(((long long)a * b) % p); }
static int powm(int a, long long x) {
  long long res = 1, b = a % p;
  while (x) { if (x & 1) res = res * b % p; b = b * b % p; x >>= 1; }
  return (int)res;
}

typedef struct { int sz; int idx[MAXR]; int nf; int lam[MAXR + 1]; } Sup;
static Sup *SE, *ST; static int nSE, nST;

static void locator(const int *idx, int h, int *lam) {
  memset(lam, 0, sizeof(int) * (MAXR + 1)); lam[0] = 1;
  for (int a = 0; a < h; a++) {
    int x = alpha[idx[a]];
    for (int l = a + 1; l >= 1; l--) lam[l] = (lam[l - 1] + (long long)(p - x) * lam[l]) % p;
    lam[0] = (int)((long long)(p - x) * lam[0] % p);
  }
}
static int gen_sup(int h, Sup *out) {
  int idx[MAXR], cnt = 0;
  for (int i = 0; i < h; i++) idx[i] = i;
  while (1) {
    Sup *s = &out[cnt++]; s->sz = h; memcpy(s->idx, idx, sizeof(int) * h); s->nf = r - h;
    locator(idx, h, s->lam);
    int i = h - 1;
    while (i >= 0 && idx[i] == n - h + i) i--;
    if (i < 0) break;
    idx[i]++; for (int j = i + 1; j < h; j++) idx[j] = idx[j - 1] + 1;
  }
  return cnt;
}
/* F_E(s)_j = sum_l lam_l s_{j+l} */
static inline void forms(const Sup *s, const int *v, int *out) {
  for (int j = 0; j < s->nf; j++) {
    long long acc = 0;
    for (int l = 0; l <= s->sz; l++) acc += (long long)s->lam[l] * v[j + l];
    out[j] = (int)(acc % p);
  }
}
static inline int label_of(const int *Fa, const int *Fb, int nf) {
  int js = -1;
  for (int j = 0; j < nf; j++) if (Fa[j] || Fb[j]) { js = j; break; }
  if (js < 0) return -2;                 /* line inside W_E: joint, no label */
  int x = Fa[js], y = Fb[js];
  for (int j = js + 1; j < nf; j++)
    if (((long long)y * Fa[j] - (long long)x * Fb[j]) % p != 0) return -1;
  if (y == 0) return p;                  /* b in W_E, a not: point at infinity */
  return mulm((p - x) % p, inv[y]);      /* a + z b in W_E */
}
static int nullity(const int *a, const int *b, int deg) {
  int rows = 2 * (r - deg), cols = deg + 1;
  if (r - deg <= 0) return cols;
  int M[2 * MAXR][MAXR + 1];
  for (int j = 0; j < r - deg; j++) for (int l = 0; l <= deg; l++) {
    M[2 * j][l] = a[j + l]; M[2 * j + 1][l] = b[j + l]; }
  int rank = 0;
  for (int c = 0; c < cols && rank < rows; c++) {
    int piv = -1;
    for (int i = rank; i < rows; i++) if (M[i][c]) { piv = i; break; }
    if (piv < 0) continue;
    if (piv != rank) for (int l = 0; l < cols; l++) { int tmp = M[piv][l]; M[piv][l] = M[rank][l]; M[rank][l] = tmp; }
    int iv = inv[M[rank][c]];
    for (int i = rank + 1; i < rows; i++) if (M[i][c]) {
      int f = mulm(M[i][c], iv);
      for (int l = c; l < cols; l++) M[i][l] = (int)((M[i][l] + (long long)(p - f) * M[rank][l]) % p);
    }
    rank++;
  }
  return cols - rank;
}

/* statistics */
#define MAXLAB 4096
static long long hist[MAXLAB];
static int best[MAXR + 2][9];        /* best[null][min(heads,8)] = max labels  */
static long long nbest[MAXR + 2][9];
static long long nlines = 0;
static int gmax = -1; static int gex_a[MAXR], gex_b[MAXR], gex_heads, gex_null;
static int null_thresh = 2;

static uint64_t bm[80];
static void process_line_F(const int *a, const int *b, int (*Fa)[MAXR], int (*Fb)[MAXR]) {
  /* Fa, Fb: precomputed forms per support, or NULL */
  int words = (p + 1 + 63) / 64;
  for (int w = 0; w < words; w++) bm[w] = 0;
  int cnt = 0, fa[MAXR], fb[MAXR];
  for (int s = 0; s < nSE; s++) {
    const int *A, *B;
    if (Fa) { A = Fa[s]; B = Fb[s]; } else { forms(&SE[s], a, fa); forms(&SE[s], b, fb); A = fa; B = fb; }
    int lab = label_of(A, B, SE[s].nf);
    if (lab >= 0 && !((bm[lab >> 6] >> (lab & 63)) & 1)) { bm[lab >> 6] |= 1ULL << (lab & 63); cnt++; }
  }
  nlines++; hist[cnt]++;
  if (cnt < null_thresh) return;
  int heads = 0;
  for (int s = 0; s < nST; s++) {
    forms(&ST[s], a, fa); int z = 1;
    for (int j = 0; j < ST[s].nf; j++) if (fa[j]) { z = 0; break; }
    if (!z) continue;
    forms(&ST[s], b, fb);
    for (int j = 0; j < ST[s].nf; j++) if (fb[j]) { z = 0; break; }
    if (z) heads++;
  }
  int nu = nullity(a, b, t); if (nu > MAXR + 1) nu = MAXR + 1;
  int hh = heads > 8 ? 8 : heads;
  if (cnt > best[nu][hh]) { best[nu][hh] = cnt; nbest[nu][hh] = 0; }
  if (cnt == best[nu][hh]) nbest[nu][hh]++;
  if (cnt > gmax) { gmax = cnt; memcpy(gex_a, a, sizeof(int) * r); memcpy(gex_b, b, sizeof(int) * r); gex_heads = heads; gex_null = nu; }
}

/* enumerate lines of P^{d-1} in reduced echelon form; callback gets coefficient rows */
static void (*line_cb)(const int *ca, const int *cb, int d);
static void enum_lines(int d) {
  int ca[MAXR], cb[MAXR];
  for (int i = 0; i < d; i++) for (int j = i + 1; j < d; j++) {
    int fa_idx[MAXR], nfa = 0, fb_idx[MAXR], nfb = 0;
    for (int l = i + 1; l < d; l++) if (l != j) fa_idx[nfa++] = l;
    for (int l = j + 1; l < d; l++) fb_idx[nfb++] = l;
    int tot = nfa + nfb, dig[2 * MAXR]; memset(dig, 0, sizeof(dig));
    while (1) {
      memset(ca, 0, sizeof(int) * d); memset(cb, 0, sizeof(int) * d);
      ca[i] = 1; cb[j] = 1;
      for (int x = 0; x < nfa; x++) ca[fa_idx[x]] = dig[x];
      for (int x = 0; x < nfb; x++) cb[fb_idx[x]] = dig[nfa + x];
      line_cb(ca, cb, d);
      int x = 0;
      while (x < tot && dig[x] == p - 1) { dig[x] = 0; x++; }
      if (x == tot) break;
      dig[x]++;
    }
  }
}
static void cbA(const int *ca, const int *cb, int d) { (void)d; process_line_F(ca, cb, NULL, NULL); }
static const Sup *curE;
static void cbC(const int *ca, const int *cb, int d) {
  int a[MAXR], b[MAXR];
  for (int j = 0; j < r; j++) { long long sa = 0, sb = 0;
    for (int i = 0; i < d; i++) { int x = powm(alpha[curE->idx[i]], j); sa += (long long)ca[i] * x; sb += (long long)cb[i] * x; }
    a[j] = (int)(sa % p); b[j] = (int)(sb % p); }
  process_line_F(a, b, NULL, NULL);
}
static int is_rep(const Sup *s) {          /* minimal in its rotation orbit */
  if (!is_mu) return 1;
  unsigned mask = 0; for (int i = 0; i < s->sz; i++) mask |= 1u << s->idx[i];
  for (int sh = 1; sh < n; sh++) {
    unsigned m2 = ((mask << sh) | (mask >> (n - sh))) & ((1u << n) - 1);
    if (m2 < mask) return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: p n k e mode dom [part nparts]\n"); return 2; }
  p = atoi(argv[1]); n = atoi(argv[2]); k = atoi(argv[3]); e = atoi(argv[4]);
  char mode = argv[5][0]; is_mu = !strcmp(argv[6], "mu");
  int part = argc > 8 ? atoi(argv[7]) : 0, nparts = argc > 8 ? atoi(argv[8]) : 1;
  r = n - k; t = e + 1;
  inv = malloc(sizeof(int) * p); inv[0] = 0; for (int i = 1; i < p; i++) inv[i] = powm(i, p - 2);
  if (is_mu) {
    if ((p - 1) % n) { fprintf(stderr, "n does not divide p-1\n"); return 2; }
    int g = 2, w = 0;
    for (;; g++) { w = powm(g, (p - 1) / n); int ok = 1, y = 1;
      for (int i = 1; i < n; i++) { y = mulm(y, w); if (y == 1) { ok = 0; break; } }
      if (ok) break; }
    alpha[0] = 1; for (int i = 1; i < n; i++) alpha[i] = mulm(alpha[i - 1], w);
  } else for (int i = 0; i < n; i++) alpha[i] = i + 1;
  SE = malloc(sizeof(Sup) * MAXS); ST = malloc(sizeof(Sup) * MAXS);
  nSE = gen_sup(e, SE); nST = (t <= r) ? gen_sup(t, ST) : 0;
  for (int i = 0; i <= MAXR + 1; i++) for (int j = 0; j < 9; j++) best[i][j] = -1;
  null_thresh = (mode == 'B' && p > 20) ? 3 : 0;

  if (mode == 'A') { line_cb = cbA; enum_lines(r); }
  else if (mode == 'C') {
    line_cb = cbC; int c = 0;
    for (int s = 0; s < nST; s++) { if (!is_rep(&ST[s])) continue; if ((c++ % nparts) != part) continue; curE = &ST[s]; enum_lines(t); }
  } else if (mode == 'B') {
    /* points: for each E in SE, each c in P^{e-1} */
    long long per = 1, pw = 1; for (int i = 1; i < e; i++) { pw *= p; per += pw; }
    long long np = per * nSE;
    int (*pts)[MAXR] = malloc(sizeof(int[MAXR]) * np);
    int *pE = malloc(sizeof(int) * np);
    long long q = 0;
    for (int s = 0; s < nSE; s++) {
      for (int lead = 0; lead < e; lead++) {
        int freec = e - 1 - lead; long long tot = 1; for (int i = 0; i < freec; i++) tot *= p;
        for (long long code = 0; code < tot; code++) {
          int c[MAXR]; memset(c, 0, sizeof(c)); c[lead] = 1; long long cc = code;
          for (int i = lead + 1; i < e; i++) { c[i] = (int)(cc % p); cc /= p; }
          for (int j = 0; j < r; j++) { long long acc = 0;
            for (int i = 0; i < e; i++) acc += (long long)c[i] * powm(alpha[SE[s].idx[i]], j);
            pts[q][j] = (int)(acc % p); }
          pE[q] = s; q++;
        }
      }
    }
    /* form table: uint16 [np][nSE][nf] */
    int nf = r - e;
    uint16_t *Ftab = malloc(sizeof(uint16_t) * np * nSE * nf);
    for (long long i = 0; i < np; i++) for (int s = 0; s < nSE; s++) {
      int f[MAXR]; forms(&SE[s], pts[i], f);
      for (int j = 0; j < nf; j++) Ftab[(i * nSE + s) * nf + j] = (uint16_t)f[j];
    }
    static int Fa[MAXS][MAXR], Fb[MAXS][MAXR];
    long long c1 = 0;
    for (long long i1 = 0; i1 < np; i1++) {
      if (!is_rep(&SE[pE[i1]])) continue;
      if ((c1++ % nparts) != part) continue;
      for (int s = 0; s < nSE; s++) for (int j = 0; j < nf; j++) Fa[s][j] = Ftab[(i1 * nSE + s) * nf + j];
      for (long long i2 = 0; i2 < np; i2++) {
        /* skip proportional points */
        int prop = 1, x = -1, y = -1;
        for (int j = 0; j < r; j++) if (pts[i1][j] || pts[i2][j]) { x = pts[i1][j]; y = pts[i2][j]; break; }
        for (int j = 0; j < r && prop; j++) if (((long long)x * pts[i2][j] - (long long)y * pts[i1][j]) % p) prop = 0;
        if (prop) continue;
        for (int s = 0; s < nSE; s++) for (int j = 0; j < nf; j++) Fb[s][j] = Ftab[(i2 * nSE + s) * nf + j];
        process_line_F(pts[i1], pts[i2], Fa, Fb);
      }
    }
  }
  printf("# p=%d n=%d k=%d r=%d e=%d t=%d mode=%c dom=%s part=%d/%d\n", p, n, k, r, e, t, mode, argv[6], part, nparts);
  printf("# domain:"); for (int i = 0; i < n; i++) printf(" %d", alpha[i]); printf("\n");
  printf("lines_processed %lld\n", nlines);
  printf("label_histogram:"); for (int c = 0; c < MAXLAB; c++) if (hist[c]) printf(" %d:%lld", c, hist[c]); printf("\n");
  printf("max_labels %d (example heads=%d null_t=%d)\n", gmax, gex_heads, gex_null);
  printf("example a:"); for (int j = 0; j < r; j++) printf(" %d", gex_a[j]); printf("  b:"); for (int j = 0; j < r; j++) printf(" %d", gex_b[j]); printf("\n");
  printf("max labels by (null_t, heads_t) over lines with >= %d labels  [count attaining]:\n", null_thresh);
  for (int nu = 0; nu <= MAXR + 1; nu++) for (int h = 0; h < 9; h++) if (best[nu][h] >= 0)
    printf("  null=%d heads=%d%s : max_labels=%d [%lld]\n", nu, h, h == 8 ? "+" : "", best[nu][h], nbest[nu][h]);
  return 0;
}
