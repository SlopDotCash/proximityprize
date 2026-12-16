/* Involution lemma check modulo a big prime P given in decimal (e.g. the benchmark primes P1, P2).
   Same enumeration as inv_involution_lemma.c: involutions defined by two disjoint pairs {1, z^b},
   {z^c, z^d} of mu_n; types c/x (B == 0), -x (A == C == 0), other; count 2-cycles via num^n == den^n.
   Usage: inv_involution_lemma_gmp nu P_decimal */
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
int main(int argc, char **argv){
  char *end = NULL;
  long nu_in = argc == 3 ? strtol(argv[1], &end, 10) : 0;
  if (argc != 3 || end == argv[1] || *end != '\0' || nu_in < 2 || nu_in > 7) { fprintf(stderr, "usage: inv_involution_lemma_gmp nu P_decimal (2 <= nu <= 7)\n"); return 2; }
  int nu = (int)nu_in; int n = 1 << nu;
  mpz_t P, z, g, t, e, A, B, C, Bp, s1, p1, s2, p2, m1, m2, num, den, x, tmp, tmp2;
  mpz_inits(P, z, g, t, e, A, B, C, Bp, s1, p1, s2, p2, m1, m2, num, den, x, tmp, tmp2, NULL);
  if (mpz_set_str(P, argv[2], 10) != 0 || mpz_cmp_ui(P, 1) <= 0) { fprintf(stderr, "usage: inv_involution_lemma_gmp nu P_decimal (2 <= nu <= 7, P > 1)\n"); return 2; }
  mpz_sub_ui(e, P, 1); mpz_tdiv_r_ui(t, e, n); if (mpz_sgn(t)) { printf("P != 1 mod n\n"); return 1; }
  mpz_divexact_ui(e, e, n);
  for (unsigned long gg = 2;; gg++) { mpz_set_ui(g, gg); mpz_powm(z, g, e, P); mpz_powm_ui(t, z, n/2, P); if (mpz_cmp_ui(t, 1)) break; }
  mpz_t *pt = malloc(sizeof(mpz_t) * n);
  for (int i = 0; i < n; i++) { mpz_init(pt[i]); mpz_powm_ui(pt[i], z, i, P); }
  long long maxc[3] = {0,0,0}; long long hist[64] = {0}; long long ninv = 0;
  for (int b = 1; b < n; b++) {
    mpz_add(s1, pt[0], pt[b]); mpz_mod(s1, s1, P); mpz_mul(p1, pt[0], pt[b]); mpz_mod(p1, p1, P);
    mpz_neg(m1, s1); mpz_mod(m1, m1, P);
    for (int c = 1; c < n; c++) { if (c == b) continue;
      for (int d = c + 1; d < n; d++) { if (d == b) continue;
        mpz_add(s2, pt[c], pt[d]); mpz_mod(s2, s2, P); mpz_mul(p2, pt[c], pt[d]); mpz_mod(p2, p2, P);
        mpz_neg(m2, s2); mpz_mod(m2, m2, P);
        mpz_sub(A, m1, m2); mpz_mod(A, A, P);
        mpz_sub(Bp, p2, p1); mpz_mod(Bp, Bp, P);
        mpz_mul(tmp, p1, m2); mpz_mul(tmp2, m1, p2); mpz_sub(C, tmp, tmp2); mpz_mod(C, C, P);
        mpz_neg(B, Bp); mpz_mod(B, B, P);
        ninv++;
        int type = (mpz_sgn(B) == 0) ? 0 : ((mpz_sgn(A) == 0 && mpz_sgn(C) == 0) ? 1 : 2);
        mpz_mul(tmp, B, B); mpz_mul(tmp2, A, C); mpz_sub(tmp, tmp, tmp2); mpz_mod(tmp, tmp, P);
        if (mpz_sgn(tmp) == 0) continue;
        int cnt = 0;
        for (int i = 0; i < n; i++) {
          mpz_mul(den, A, pt[i]); mpz_sub(den, den, B); mpz_mod(den, den, P); if (!mpz_sgn(den)) continue;
          mpz_mul(num, B, pt[i]); mpz_sub(num, num, C); mpz_mod(num, num, P); if (!mpz_sgn(num)) continue;
          mpz_mul(tmp, pt[i], den); mpz_mod(tmp, tmp, P); if (!mpz_cmp(tmp, num)) continue;
          for (int r = 0; r < nu; r++) { mpz_mul(num, num, num); mpz_mod(num, num, P); mpz_mul(den, den, den); mpz_mod(den, den, P); }
          if (!mpz_cmp(num, den)) cnt++;
        }
        cnt /= 2;
        if (cnt > maxc[type]) maxc[type] = cnt;
        if (type == 2) hist[cnt]++;
      }}
  }
  printf("n=%d P=%s involutions=%lld\n", n, argv[2], ninv);
  printf("max 2-cycles: c/x type %lld, -x type %lld, other %lld\n", maxc[0], maxc[1], maxc[2]);
  printf("histogram (other):"); for (int i = 0; i < 64; i++) if (hist[i]) printf(" %d:%lld", i, hist[i]); printf("\n");
  return 0;
}
