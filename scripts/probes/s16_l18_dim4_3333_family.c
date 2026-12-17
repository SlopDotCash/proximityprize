/* Lane 18: one-parameter families through (3,3,3,3) solutions on mu_n.
 *
 * Input (stdin): lines "m0 m1 m2 m3" (hex masks of four pairwise disjoint 3-subsets of
 * exponents mod n) of quadruples whose split cubics are linearly dependent.
 * For each quadruple, with its 12 points zeta^{e_i} listed set by set, search all directions
 * v in {0,1,2}^12 (not constant) such that the points zeta^{e_i} s^{v_i} give dependent cubics
 * identically in an indeterminate s.  The determinant is then a polynomial in s of degree <= 12
 * with coefficients in Z[zeta_n] whose conjugates have modulus <= 216; it is declared zero only
 * if it vanishes at 13 distinct values of s modulo each of five 31-bit primes p = 1 mod n
 * (a degree-one prime above each), which forces every coefficient to have norm divisible by a
 * product > 2^154 > 216^(n/2) for n <= 32, i.e. to vanish.  A direction found this way is an
 * exact one-parameter family of solutions over every field containing mu_n, through the input
 * quadruple (s = 1); setting s = zeta^t gives solutions on mu_n for every t.
 *
 * usage: s16_l18_dim4_3333_family N [all] < reps.txt
 * Output per quadruple: number of directions found and up to three of them (all of them with 'all').
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef int64_t i64;
#define NP 5
static i64 PR[NP], Z[NP][64];
static int n;
static i64 pw(i64 b, i64 e, i64 p) { i64 r = 1; b %= p; if (b < 0) b += p;
  while (e) { if (e & 1) r = (__int128)r * b % p; b = (__int128)b * b % p; e >>= 1; } return r; }
static int isprime(i64 m) { for (i64 i = 2; i * i <= m; i++) if (m % i == 0) return 0; return m > 1; }
static i64 md(i64 a, i64 p) { a %= p; return a < 0 ? a + p : a; }
static i64 det3(i64 a[3][3], i64 p) {
  __int128 d = (__int128)a[0][0] * md((__int128)a[1][1] * a[2][2] % p - (__int128)a[1][2] * a[2][1] % p, p)
             - (__int128)a[0][1] * md((__int128)a[1][0] * a[2][2] % p - (__int128)a[1][2] * a[2][0] % p, p)
             + (__int128)a[0][2] * md((__int128)a[1][0] * a[2][1] % p - (__int128)a[1][1] * a[2][0] % p, p);
  return md((i64)(d % p), p);
}
static i64 det4(i64 M[4][4], i64 p) {
  i64 s = 0;
  for (int c = 0; c < 4; c++) {
    i64 m[3][3];
    for (int r = 1; r < 4; r++) { int cc = 0; for (int k = 0; k < 4; k++) if (k != c) m[r - 1][cc++] = M[r][k]; }
    i64 term = (__int128)M[0][c] * det3(m, p) % p;
    s = (c & 1) ? md(s - term, p) : md(s + term, p);
  }
  return s;
}
/* det for points x[12] (values mod p) */
static i64 detpts(const i64 *x, i64 p) {
  i64 M[4][4];
  for (int r = 0; r < 4; r++) {
    i64 a = x[3 * r], b = x[3 * r + 1], c = x[3 * r + 2];
    M[r][0] = 1; M[r][1] = (a + b + c) % p;
    M[r][2] = ((__int128)a * b % p + (__int128)a * c % p + (__int128)b * c % p) % p;
    M[r][3] = (__int128)a * b % p * c % p;
  }
  return det4(M, p);
}
int main(int argc, char **argv) {
  n = atoi(argv[1]);
  i64 p = (1LL << 31) - ((1LL << 31) % n) + 1; int np = 0;
  while (np < NP) { p -= n; if (isprime(p)) PR[np++] = p; }
  for (int q = 0; q < NP; q++) {
    i64 pq = PR[q], g = 2, z;
    for (;; g++) { z = pw(g, (pq - 1) / n, pq); if (pw(z, n / 2, pq) == pq - 1) break; }
    for (int i = 0; i < n; i++) Z[q][i] = pw(z, i, pq);
  }
  unsigned long long m[4];
  int pow3[13]; pow3[0] = 1; for (int i = 1; i <= 12; i++) pow3[i] = pow3[i - 1] * 3;
  while (scanf("%llx %llx %llx %llx", &m[0], &m[1], &m[2], &m[3]) == 4) {
    int e[12], k = 0;
    for (int r = 0; r < 4; r++) for (int x = 0; x < n; x++) if (m[r] >> x & 1) e[k++] = x;
    int found = 0; static int ex[4096][12];
    for (int code = 0; code < pow3[12]; code++) {
      int v[12], c = code, mn = 9, mx = -1;
      for (int i = 0; i < 12; i++) { v[i] = c % 3; c /= 3; if (v[i] < mn) mn = v[i]; if (v[i] > mx) mx = v[i]; }
      if (mn != 0 || mx == 0) continue;
      int ok = 1;
      for (int q = 0; q < NP && ok; q++) {
        i64 pq = PR[q];
        for (int t = 0; t < 13 && ok; t++) {
          i64 s = 1234567 + 7919 * t + 104729 * q, s2 = (__int128)s * s % pq, x[12];
          for (int i = 0; i < 12; i++) x[i] = (__int128)Z[q][e[i]] * (v[i] == 0 ? 1 : v[i] == 1 ? s : s2) % pq;
          if (detpts(x, pq)) ok = 0;
        }
      }
      if (ok) { if (found < 4096) for (int i = 0; i < 12; i++) ex[found][i] = v[i]; found++; }
    }
    printf("%llx %llx %llx %llx  points", m[0], m[1], m[2], m[3]);
    for (int i = 0; i < 12; i++) printf("%s%d", i % 3 ? "," : " ", e[i]);
    printf("  directions %d", found);
    for (int f = 0; f < found && f < (argc > 2 ? 4096 : 3); f++) { printf(" ["); for (int i = 0; i < 12; i++) printf("%s%d", i % 3 ? "" : (i ? "|" : ""), ex[f][i]); printf("]"); }
    printf("\n");
    fflush(stdout);
  }
  return 0;
}
