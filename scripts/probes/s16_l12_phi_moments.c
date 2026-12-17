// s16_l12_phi_moments.c  --  closed-form power-sum checks of the Phi half-window table.
//
// For a prime p < 2^190, n = 2^k | p-1 and g of order n, let Phi(r) = (g^r - 1)^n mod p.
// Binomial expansion and orthogonality of the n-th roots of unity give, for every j >= 1,
//     sum_{t in mu_n} (1 - t)^(n j) = n * sum_{i=0}^{j} C(n j, n i)      (in F_p, n even),
// and Phi(r) = Phi(n - r), Phi(n/2) = 2^n, Phi(0) = 0.  Hence
//     M1 := sum_{r=1}^{n/2} Phi(r)   = n + 2^(n-1),
//     M2 := sum_{r=1}^{n/2} Phi(r)^2 = n + n*C(2n,n)/2 + 2^(2n-1)        (mod p).
// This program recomputes the table, accumulates M1 and M2, evaluates both right-hand
// sides independently (C(2n,n) by 2n modular multiplications and one inversion), and
// compares.  It is an arithmetic audit of the table, not a distinctness check.
//
// Usage:  s16_l12_phi_moments K P G THREADS
// Build:  gcc -O2 -pthread -o s16_l12_phi_moments s16_l12_phi_moments.c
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


typedef struct { int id; u64 lo, hi; u64 gm[3]; u64 s1[3], s2[3]; } job_t;

static void *worker(void *arg) {
  job_t *J = (job_t *)arg;
  u64 x[3], y[3], z[3];
  memset(J->s1, 0, 24); memset(J->s2, 0, 24);
  mpow(x, J->gm, J->lo);
  for (u64 r = J->lo; r <= J->hi; r++) {
    submod(y, x, RONE);
    for (int i = 0; i < K; i++) mmul(y, y, y);
    addmod(J->s1, J->s1, y);
    mmul(z, y, y);
    addmod(J->s2, J->s2, z);
    mmul(x, x, J->gm);
  }
  return NULL;
}
// Montgomery power with a 3-limb exponent
static void mpow3(u64 r[3], const u64 base[3], const u64 e[3]) {
  u64 acc[3], b[3];
  memcpy(acc, RONE, 24); memcpy(b, base, 24);
  for (int i = 0; i < 192; i++) {
    if ((e[i / 64] >> (i % 64)) & 1) mmul(acc, acc, b);
    mmul(b, b, b);
  }
  memcpy(r, acc, 24);
}
static void tomont_u64(u64 r[3], u64 v) { u64 t[3] = {v, 0, 0}; mmul(r, t, R2); }
static void print_dec(const char *label, const u64 m[3]) {
  u64 one[3] = {1, 0, 0}, v[3]; char dec[80];
  mmul(v, m, one); to_dec(dec, v);
  printf("%s=%s\n", label, dec);
}

int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: %s K P G THREADS\n", argv[0]); return 2; }
  K = atoi(argv[1]); N = 1ULL << K;
  parse_dec(P, argv[2]);
  u64 g[3]; parse_dec(g, argv[3]);
  int T = atoi(argv[4]);
  if (K < 2 || K > 40 || T < 1 || T > 64) { fprintf(stderr, "bad K/THREADS\n"); return 2; }
  if (P[2] >> 62) { fprintf(stderr, "P too large\n"); return 2; }
  if ((P[0] - 1) & (N - 1)) { fprintf(stderr, "n does not divide p-1\n"); return 2; }
  u64 inv = 1; for (int i = 0; i < 6; i++) inv *= 2 - P[0] * inv; NINV = (u64)0 - inv;
  u64 acc[3] = {1, 0, 0};
  for (int i = 0; i < 192; i++) addmod(acc, acc, acc);
  memcpy(RONE, acc, 24);
  for (int i = 0; i < 192; i++) addmod(acc, acc, acc);
  memcpy(R2, acc, 24);
  u64 gm[3]; mmul(gm, g, R2);
  u64 h[3], one[3] = {1, 0, 0}, mone[3];
  submod(mone, P, one); mmul(mone, mone, R2);
  mpow(h, gm, N / 2);
  if (memcmp(h, mone, 24)) { fprintf(stderr, "g^(n/2) != -1\n"); return 5; }

  pthread_t th[64]; job_t jobs[64];
  u64 total = N / 2, per = total / T;
  for (int t = 0; t < T; t++) {
    jobs[t].id = t; jobs[t].lo = 1 + per * t;
    jobs[t].hi = (t == T - 1) ? total : per * (t + 1);
    memcpy(jobs[t].gm, gm, 24);
    pthread_create(&th[t], NULL, worker, &jobs[t]);
  }
  u64 M1[3] = {0, 0, 0}, M2[3] = {0, 0, 0};
  for (int t = 0; t < T; t++) {
    pthread_join(th[t], NULL);
    addmod(M1, M1, jobs[t].s1); addmod(M2, M2, jobs[t].s2);
  }
  // closed forms (Montgomery domain)
  u64 two[3], nm[3], C1[3], C2[3], t1[3], half[3], num[3], den[3], pm2[3], e2[3] = {2, 0, 0};
  tomont_u64(two, 2); tomont_u64(nm, N);
  mpow(t1, two, N - 1); addmod(C1, nm, t1);            // n + 2^(n-1)
  memcpy(num, RONE, 24); memcpy(den, RONE, 24);
  u64 a[3], b[3];
  tomont_u64(a, N); tomont_u64(b, 0);
  for (u64 i = 1; i <= N; i++) {
    addmod(a, a, RONE); addmod(b, b, RONE);            // a = n + i, b = i
    mmul(num, num, a); mmul(den, den, b);
  }
  sub3(pm2, P, e2);
  mpow3(den, den, pm2);                                 // den^(p-2)
  mmul(num, num, den);                                  // C(2n, n)
  mpow3(half, two, pm2);                                // 1/2
  mmul(t1, num, nm); mmul(t1, t1, half);                // n*C(2n,n)/2
  addmod(C2, nm, t1);
  mpow(t1, two, 2 * N - 1); addmod(C2, C2, t1);         // + 2^(2n-1)
  printf("n=2^%d\n", K);
  print_dec("M1_table", M1); print_dec("M1_closed", C1);
  print_dec("M2_table", M2); print_dec("M2_closed", C2);
  print_dec("binom_2n_n_mod_p", num);
  int ok1 = !memcmp(M1, C1, 24), ok2 = !memcmp(M2, C2, 24);
  printf("M1_match=%s M2_match=%s\n", ok1 ? "true" : "false", ok2 ? "true" : "false");
  return (ok1 && ok2) ? 0 : 1;
}
