// s16_l12_phi_window.c  --  exact Phi half-window table for a 2-power subgroup.
//
// For a prime p < 2^190, n = 2^k | p-1 and g of order n, computes
//     Phi(r) = (g^r - 1)^n mod p,   1 <= r <= n/2,
// sorts the n/2 values, reports every collision Phi(r) = Phi(s), r != s, and
// writes the canonical JSON image stream of the in-tree probe
// (scripts/probes/probe_g139_phi_certificate.py):
//     ["v_0","v_1",...,"v_{n/2-1}"]\n       (decimal, ascending, duplicates kept)
// to stdout, to be piped into sha256sum.  All arithmetic is exact
// (3-limb Montgomery multiplication); no floating point, no hashing of values.
//
// Usage:  s16_l12_phi_window K P G THREADS WORKDIR > image_stream
//   phase 1: THREADS workers bucket (value, r) records by the top 6 bits into WORKDIR
//   phase 2: each bucket is loaded, sorted by (value, r), checked, streamed
// Summary and collisions go to stderr.
//
// Build: gcc -O2 -pthread -o s16_l12_phi_window s16_l12_phi_window.c
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 P[3], NINV, RONE[3], R2[3];
static int K, BITLEN, SHIFT;
static u64 N;
static const char *WORKDIR;
#define NB 64

static int geq(const u64 a[3], const u64 b[3]) {
  for (int i = 2; i >= 0; i--) { if (a[i] != b[i]) return a[i] > b[i]; }
  return 1;
}
static void sub3(u64 r[3], const u64 a[3], const u64 b[3]) {
  u128 br = 0;
  for (int i = 0; i < 3; i++) {
    u128 d = (u128)a[i] - b[i] - br;
    r[i] = (u64)d; br = (d >> 64) & 1;
  }
}
static void add3(u64 r[3], const u64 a[3], const u64 b[3]) {
  u128 c = 0;
  for (int i = 0; i < 3; i++) { c += (u128)a[i] + b[i]; r[i] = (u64)c; c >>= 64; }
}
// r = a + b mod P for a, b < P  (P < 2^190 so no limb overflow)
static void addmod(u64 r[3], const u64 a[3], const u64 b[3]) {
  u64 t[3]; add3(t, a, b);
  if (geq(t, P)) sub3(r, t, P); else memcpy(r, t, 24);
}
static void submod(u64 r[3], const u64 a[3], const u64 b[3]) {
  if (geq(a, b)) sub3(r, a, b);
  else { u64 t[3]; add3(t, a, P); sub3(r, t, b); }
}
// Montgomery product a*b*2^-192 mod P
static inline void mmul(u64 r[3], const u64 a[3], const u64 b[3]) {
  u64 t0 = 0, t1 = 0, t2 = 0, t3 = 0, t4 = 0;
  for (int i = 0; i < 3; i++) {
    u128 c;
    u64 bi = b[i];
    c = (u128)a[0] * bi + t0; t0 = (u64)c; c >>= 64;
    c += (u128)a[1] * bi + t1; t1 = (u64)c; c >>= 64;
    c += (u128)a[2] * bi + t2; t2 = (u64)c; c >>= 64;
    c += t3; t3 = (u64)c; t4 = (u64)(c >> 64);
    u64 m = t0 * NINV;
    c = (u128)m * P[0] + t0; c >>= 64;
    c += (u128)m * P[1] + t1; t0 = (u64)c; c >>= 64;
    c += (u128)m * P[2] + t2; t1 = (u64)c; c >>= 64;
    c += t3; t2 = (u64)c; t3 = t4 + (u64)(c >> 64);
  }
  u64 t[3] = {t0, t1, t2};
  if (t3 || geq(t, P)) sub3(r, t, P); else memcpy(r, t, 24);
}
static void parse_dec(u64 r[3], const char *s) {
  r[0] = r[1] = r[2] = 0;
  for (; *s; s++) {
    if (*s < '0' || *s > '9') { fprintf(stderr, "bad decimal\n"); exit(2); }
    u128 c = (u128)(*s - '0');
    for (int i = 0; i < 3; i++) { c += (u128)r[i] * 10; r[i] = (u64)c; c >>= 64; }
    if (c) { fprintf(stderr, "decimal overflow\n"); exit(2); }
  }
}
// decimal string of a 192-bit value; returns length
static int to_dec(char *out, const u64 v[3]) {
  u64 a[3] = {v[0], v[1], v[2]};
  u64 parts[4]; int np = 0;
  const u64 B = 10000000000000000000ULL; // 10^19
  while (a[0] | a[1] | a[2]) {
    u128 rem = 0;
    for (int i = 2; i >= 0; i--) {
      u128 cur = (rem << 64) | a[i];
      a[i] = (u64)(cur / B); rem = cur % B;
    }
    parts[np++] = (u64)rem;
  }
  if (np == 0) { out[0] = '0'; out[1] = 0; return 1; }
  int len = sprintf(out, "%llu", (unsigned long long)parts[np - 1]);
  for (int i = np - 2; i >= 0; i--) len += sprintf(out + len, "%019llu", (unsigned long long)parts[i]);
  return len;
}
static void mpow(u64 r[3], const u64 base[3], u64 e) { // Montgomery domain
  u64 acc[3], b[3];
  memcpy(acc, RONE, 24); memcpy(b, base, 24);
  while (e) { if (e & 1) mmul(acc, acc, b); mmul(b, b, b); e >>= 1; }
  memcpy(r, acc, 24);
}

typedef struct { u64 v2, v1, v0, r; } rec_t;
typedef struct { int id; u64 lo, hi; u64 gm[3]; u64 count; } job_t;

static void *worker(void *arg) {
  job_t *J = (job_t *)arg;
  FILE *f[NB];
  char name[4096];
  for (int b = 0; b < NB; b++) {
    snprintf(name, sizeof name, "%s/b%02d_t%02d.bin", WORKDIR, b, J->id);
    f[b] = fopen(name, "wb");
    if (!f[b]) { perror(name); exit(3); }
    setvbuf(f[b], NULL, _IOFBF, 1 << 18);
  }
  u64 x[3], y[3], one[3] = {1, 0, 0}, v[3];
  mpow(x, J->gm, J->lo);
  for (u64 r = J->lo; r <= J->hi; r++) {
    submod(y, x, RONE);                 // g^r - 1 (Montgomery form)
    for (int i = 0; i < K; i++) mmul(y, y, y);   // ^(2^K) = ^n
    mmul(v, y, one);                    // leave Montgomery form: canonical in [0,P)
    rec_t rc = {v[2], v[1], v[0], r};
    int b;
    if (SHIFT >= 128) b = (int)(v[2] >> (SHIFT - 128));
    else if (SHIFT >= 64) b = (int)(((u128)v[2] << 64 | v[1]) >> (SHIFT - 64));
    else b = (int)(((u128)v[1] << 64 | v[0]) >> SHIFT);
    if (b < 0 || b >= NB) { fprintf(stderr, "bucket error\n"); exit(4); }
    fwrite(&rc, sizeof rc, 1, f[b]);
    J->count++;
    mmul(x, x, J->gm);
  }
  for (int b = 0; b < NB; b++) if (fclose(f[b])) { perror("fclose"); exit(3); }
  return NULL;
}
static int cmp(const void *a, const void *b) {
  const rec_t *x = a, *y = b;
  if (x->v2 != y->v2) return x->v2 < y->v2 ? -1 : 1;
  if (x->v1 != y->v1) return x->v1 < y->v1 ? -1 : 1;
  if (x->v0 != y->v0) return x->v0 < y->v0 ? -1 : 1;
  if (x->r != y->r) return x->r < y->r ? -1 : 1;
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: %s K P G THREADS WORKDIR\n", argv[0]); return 2; }
  K = atoi(argv[1]); N = 1ULL << K;
  parse_dec(P, argv[2]);
  u64 g[3]; parse_dec(g, argv[3]);
  int T = atoi(argv[4]); WORKDIR = argv[5];
  if (K < 2 || K > 40 || T < 1 || T > 64) { fprintf(stderr, "bad K/THREADS\n"); return 2; }
  if (P[2] >> 62) { fprintf(stderr, "P too large\n"); return 2; }
  if (!(P[0] & 1) || !geq(P, g) ) { fprintf(stderr, "bad P/G\n"); return 2; }
  BITLEN = 0;
  for (int i = 2; i >= 0 && !BITLEN; i--)
    if (P[i]) BITLEN = 64 * i + 64 - __builtin_clzll(P[i]);
  SHIFT = BITLEN > 6 ? BITLEN - 6 : 0;
  // p - 1 divisible by n
  { u64 pm1 = P[0] - 1; if (pm1 & (N - 1)) { fprintf(stderr, "n does not divide p-1\n"); return 2; } }
  // Montgomery constants
  u64 inv = 1; for (int i = 0; i < 6; i++) inv *= 2 - P[0] * inv; NINV = (u64)0 - inv;
  u64 acc[3] = {1, 0, 0};
  for (int i = 0; i < 192; i++) addmod(acc, acc, acc);
  memcpy(RONE, acc, 24);
  for (int i = 0; i < 192; i++) addmod(acc, acc, acc);
  memcpy(R2, acc, 24);
  u64 gm[3]; mmul(gm, g, R2);
  // order check: g^(n/2) = -1, g^n = 1
  u64 h[3], pm1m[3], one[3] = {1, 0, 0}, out[3];
  mpow(h, gm, N / 2);
  submod(pm1m, P, one); mmul(pm1m, pm1m, R2);
  int half_ok = !memcmp(h, pm1m, 24);
  mmul(h, h, h);
  int full_ok = !memcmp(h, RONE, 24);
  mmul(out, RONE, one);
  if (!(out[0] == 1 && out[1] == 0 && out[2] == 0)) { fprintf(stderr, "Montgomery self-test failed\n"); return 5; }
  fprintf(stderr, "n=2^%d bitlen(p)=%d g^(n/2)==-1:%d g^n==1:%d\n", K, BITLEN, half_ok, full_ok);
  if (!half_ok || !full_ok) { fprintf(stderr, "g does not have exact order n\n"); return 5; }

  // phase 1
  pthread_t th[64]; job_t jobs[64];
  u64 total = N / 2, per = total / T;
  for (int t = 0; t < T; t++) {
    jobs[t].id = t; jobs[t].lo = 1 + per * t;
    jobs[t].hi = (t == T - 1) ? total : per * (t + 1);
    memcpy(jobs[t].gm, gm, 24); jobs[t].count = 0;
    pthread_create(&th[t], NULL, worker, &jobs[t]);
  }
  u64 written = 0;
  for (int t = 0; t < T; t++) { pthread_join(th[t], NULL); written += jobs[t].count; }
  fprintf(stderr, "phase1 records=%llu\n", (unsigned long long)written);

  // phase 2
  u64 merged = 0, collisions = 0, shown = 0;
  rec_t prev; int have_prev = 0;
  char name[4096], dec[80];
  static char obuf[1 << 20];
  setvbuf(stdout, obuf, _IOFBF, sizeof obuf);
  fputc('[', stdout);
  u64 xr = 0, sum_r = 0;
  for (int b = 0; b < NB; b++) {
    size_t cnt = 0, cap = 1 << 16;
    rec_t *a = malloc(cap * sizeof(rec_t));
    for (int t = 0; t < T; t++) {
      snprintf(name, sizeof name, "%s/b%02d_t%02d.bin", WORKDIR, b, t);
      FILE *f = fopen(name, "rb"); if (!f) { perror(name); return 3; }
      for (;;) {
        if (cnt == cap) { cap *= 2; a = realloc(a, cap * sizeof(rec_t)); if (!a) { fprintf(stderr, "oom\n"); return 6; } }
        size_t got = fread(a + cnt, sizeof(rec_t), cap - cnt, f);
        cnt += got; if (got == 0) break;
      }
      fclose(f); remove(name);
    }
    qsort(a, cnt, sizeof(rec_t), cmp);
    for (size_t i = 0; i < cnt; i++) {
      if (have_prev) {
        int c = (prev.v2 == a[i].v2 && prev.v1 == a[i].v1 && prev.v0 == a[i].v0);
        if (c) {
          collisions++;
          if (shown < 64) { fprintf(stderr, "collision r=%llu s=%llu\n", (unsigned long long)prev.r, (unsigned long long)a[i].r); shown++; }
        } else if (cmp(&prev, &a[i]) >= 0) { fprintf(stderr, "ordering error across buckets\n"); return 7; }
      }
      u64 v[3] = {a[i].v0, a[i].v1, a[i].v2};
      if (geq(v, P)) { fprintf(stderr, "non-canonical value\n"); return 7; }
      int len = to_dec(dec, v);
      if (merged) fputc(',', stdout);
      fputc('"', stdout); fwrite(dec, 1, len, stdout); fputc('"', stdout);
      prev = a[i]; have_prev = 1; merged++;
      xr ^= a[i].r; sum_r += a[i].r;
    }
    free(a);
  }
  fputs("]\n", stdout);
  if (fflush(stdout)) { perror("stdout"); return 3; }
  // every r in 1..n/2 exactly once is implied by phase 1 loops; cross-check index sums
  u64 exp_sum = (total % 2 == 0) ? (total / 2) * (total + 1) : total * ((total + 1) / 2);
  fprintf(stderr, "merged_count=%llu domain_size=%llu collision_count=%llu injective=%s index_sum_ok=%d\n",
          (unsigned long long)merged, (unsigned long long)total, (unsigned long long)collisions,
          (collisions == 0 && merged == total) ? "true" : "false", sum_r == exp_sum);
  (void)xr;
  return 0;
}
