/*
 * plcheck.c -- exact failure profile of the "parity lemma with s test points" in F_p.
 *
 * For disjoint A, B in Z/n (exponents, point i <-> g^i, |A| = |B| = m) put R = Z_A/Z_B and, for a
 * parity class eps in {0,1} and a value v, M_eps(v) = #{x in class eps, x not in A u B : R(x) = v}.
 *   PL(s) fails at (A,B,eps,v)  iff  M_eps(v) >= s and A, B are not both antipodally symmetric on
 *                                    the class 1-eps;
 *   PL*(k) fails at (A,B,v)     iff  min(M_0(v), M_1(v)) >= k and A, B are not both globally
 *                                    antipodally symmetric.
 * (Characteristic 0: PL(3) and PL*(3) hold -- the in-tree three-centre parity lemma.)
 * The program enumerates all A that are dihedral-canonical and all B of the same size in the
 * complement, for m = 1..mmax, and prints for each m the largest failing s for PL and for PL*,
 * and the number of failing (A,B,eps,v) at each multiplicity (A canonical, B arbitrary).
 * The dihedral group maps failures to failures (odd rotations exchange the two classes), so the
 * maxima are exact over all pairs.
 *
 * Usage: ./plcheck n p mmax threads      (n <= 32, n | p-1, p < 2^31 prime)
 * Build: gcc -O3 -march=native -pthread -o plcheck plcheck.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static int n, mmax;
static uint64_t p, pm1;
static uint32_t L[32][32];
static uint32_t *canon; static long ncanon;
static long next_idx = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static int cur_m;
#define MAXS 33
static long long hist1[MAXS], hist2[MAXS];

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (unsigned __int128)a * b % m; }
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) { uint64_t r = 1; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static uint64_t fac[64]; static int nfac = 0;
static void factor(uint64_t x) { for (uint64_t q = 2; q * q <= x; q++) if (x % q == 0) { fac[nfac++] = q; while (x % q == 0) x /= q; } if (x > 1) fac[nfac++] = x; }
static int is_primitive(uint64_t h) { for (int i = 0; i < nfac; i++) if (powmod(h, pm1 / fac[i], p) == 1) return 0; return 1; }
static uint64_t hgen;
static uint64_t dlog_slow(uint64_t y) { /* p small enough for BSGS */
    uint64_t m = 1; while (m * m < pm1) m++;
    static uint64_t *tk = 0; static uint32_t *tv = 0; static uint64_t ts = 0;
    if (!tk) { ts = 1; while (ts < 4 * m) ts <<= 1; tk = calloc(ts, 8); tv = calloc(ts, 4); uint64_t c = 1;
        for (uint64_t j = 0; j < m; j++) { uint64_t h = (c * 0x9E3779B97F4A7C15ULL) & (ts - 1); while (tk[h] && tk[h] != c) h = (h + 1) & (ts - 1); if (!tk[h]) { tk[h] = c; tv[h] = (uint32_t)j; } c = mulmod(c, hgen, p); } }
    uint64_t f = powmod(powmod(hgen, m, p), pm1 - 1, p), c = y;
    for (uint64_t i = 0; i <= m; i++) { uint64_t h = (c * 0x9E3779B97F4A7C15ULL) & (ts - 1); while (tk[h]) { if (tk[h] == c) return (i * m + tv[h]) % pm1; h = (h + 1) & (ts - 1); } c = mulmod(c, f, p); }
    fprintf(stderr, "dlog fail\n"); exit(1);
}
static uint32_t FULL;
static uint32_t rotl(uint32_t x, int s) { s %= n; if (!s) return x; return ((x << s) | (x >> (n - s))) & FULL; }
static uint32_t reflect(uint32_t x) { uint32_t r = 0; for (int i = 0; i < n; i++) if (x >> i & 1) r |= 1u << ((n - i) % n); return r; }
static int is_canonical(uint32_t x) { uint32_t r = reflect(x); for (int s = 0; s < n; s++) { if (rotl(x, s) < x || rotl(r, s) < x) return 0; } return 1; }
static uint32_t EVEN, ODD;
static int anti_on(uint32_t S, uint32_t cls) { return (S & cls) == (rotl(S, n / 2) & cls); }

static int maxmult(uint32_t *v, int k, uint32_t *arg) { /* max multiplicity in v[0..k-1] */
    int best = 0;
    for (int i = 0; i < k; i++) { int c = 0; for (int j = 0; j < k; j++) c += (v[j] == v[i]); if (c > best) { best = c; *arg = v[i]; } }
    return best;
}

static void *worker(void *arg) {
    (void)arg;
    long long h1[MAXS] = {0}, h2[MAXS] = {0};
    int m = cur_m;
    uint32_t Q[32]; int comp[32];
    for (;;) {
        long idx; pthread_mutex_lock(&mtx); idx = next_idx++; pthread_mutex_unlock(&mtx);
        if (idx >= ncanon) break;
        uint32_t A = canon[idx];
        int nc = 0; for (int x = 0; x < n; x++) if (!(A >> x & 1)) comp[nc++] = x;
        for (int k = 0; k < nc; k++) { uint64_t s = 0; for (int a = 0; a < n; a++) if (A >> a & 1) s += L[comp[k]][a]; Q[k] = (uint32_t)(s % pm1); }
        /* Q[k] = log Z_A(x) - log Z_B(x): start with log Z_A, subtract columns of B */
        uint64_t cur = 0, S = (1ULL << m) - 1, lim = 1ULL << nc;
        while (S < lim) {
            uint64_t rem = cur & ~S, add = S & ~cur;
            while (rem) { int b = __builtin_ctzll(rem); rem &= rem - 1; for (int k = 0; k < nc; k++) { uint32_t v = Q[k] + L[comp[k]][comp[b]]; if (v >= pm1) v -= (uint32_t)pm1; Q[k] = v; } }
            while (add) { int b = __builtin_ctzll(add); add &= add - 1; for (int k = 0; k < nc; k++) { uint32_t l = L[comp[k]][comp[b]]; uint32_t v = Q[k] + (l ? (uint32_t)pm1 - l : 0); if (v >= pm1) v -= (uint32_t)pm1; Q[k] = v; } }
            cur = S;
            uint32_t B = 0; for (int j = 0; j < nc; j++) if (S >> j & 1) B |= 1u << comp[j];
            uint32_t ve[32], vo[32]; int ke = 0, ko = 0;
            for (int j = 0; j < nc; j++) if (!(S >> j & 1)) { if (comp[j] & 1) vo[ko++] = Q[j]; else ve[ke++] = Q[j]; }
            int antiE = anti_on(A, EVEN) && anti_on(B, EVEN);
            int antiO = anti_on(A, ODD) && anti_on(B, ODD);
            /* PL on class eps fails if mult >= s and not anti on the other class */
            /* histogram all values: count every distinct value's multiplicity */
            for (int i = 0; i < ke; i++) { int first = 1, c = 0; for (int j = 0; j < ke; j++) { if (ve[j] == ve[i]) { c++; if (j < i) first = 0; } } if (first && !antiO) h1[c]++; }
            for (int i = 0; i < ko; i++) { int first = 1, c = 0; for (int j = 0; j < ko; j++) { if (vo[j] == vo[i]) { c++; if (j < i) first = 0; } } if (first && !antiE) h1[c]++; }
            if (!(antiE && antiO)) {
                for (int i = 0; i < ke; i++) { int first = 1, c = 0; for (int j = 0; j < i; j++) if (ve[j] == ve[i]) first = 0; if (!first) continue;
                    for (int j = 0; j < ke; j++) c += (ve[j] == ve[i]); int c2 = 0; for (int j = 0; j < ko; j++) c2 += (vo[j] == ve[i]);
                    int mn = c < c2 ? c : c2; if (mn > 0) h2[mn]++; }
            }
            uint64_t c = S & -S, r = S + c; S = (((r ^ S) >> 2) / c) | r;
        }
    }
    pthread_mutex_lock(&mtx); for (int i = 0; i < MAXS; i++) { hist1[i] += h1[i]; hist2[i] += h2[i]; } pthread_mutex_unlock(&mtx);
    return NULL;
}

int main(int argc, char **argv) {
    char *end = NULL;
    long n_in = 0, mmax_in = 0, th_in = 0;
    unsigned long long p_in = 0;
    int ok = argc == 5;
    if (ok) { n_in = strtol(argv[1], &end, 10); ok = end != argv[1] && *end == '\0'; }
    if (ok) { p_in = strtoull(argv[2], &end, 10); ok = end != argv[2] && *end == '\0' && argv[2][0] != '-'; }
    if (ok) { mmax_in = strtol(argv[3], &end, 10); ok = end != argv[3] && *end == '\0'; }
    if (ok) { th_in = strtol(argv[4], &end, 10); ok = end != argv[4] && *end == '\0'; }
    if (!ok || n_in < 2 || n_in > 32 || p_in < 3 || p_in >= (1ULL << 31) || mmax_in < 1 || mmax_in > 2147483647L || th_in < 1 || th_in > 64 || (p_in - 1) % (unsigned long long)n_in) { fprintf(stderr, "usage: plcheck n p mmax threads (2 <= n <= 32, n | p-1, 3 <= p < 2^31, mmax >= 1, 1 <= threads <= 64)\n"); return 2; }
    n = (int)n_in; p = p_in; mmax = (int)mmax_in; int th = (int)th_in;
    pm1 = p - 1; factor(pm1); FULL = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);
    EVEN = 0; for (int i = 0; i < n; i += 2) EVEN |= 1u << i; ODD = FULL & ~EVEN;
    uint64_t g = 0; for (uint64_t a = 2; a < p; a++) { uint64_t x = powmod(a, pm1 / n, p); if (powmod(x, n / 2, p) != 1) { g = x; break; } }
    for (uint64_t a = 2; a < p; a++) if (is_primitive(a)) { hgen = a; break; }
    uint64_t pts[32]; for (int i = 0; i < n; i++) pts[i] = powmod(g, i, p);
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) L[x][y] = (x == y) ? 0 : (uint32_t)dlog_slow((pts[x] + p - pts[y]) % p);
    printf("# n=%d p=%llu g=%llu\n", n, (unsigned long long)p, (unsigned long long)g);
    for (int m = 1; m <= mmax && 2 * m <= n; m++) {
        cur_m = m; memset(hist1, 0, sizeof hist1); memset(hist2, 0, sizeof hist2);
        long cap = 1 << 16; canon = malloc(cap * 4); ncanon = 0;
        uint64_t lim = (n == 32) ? (1ULL << 32) : (1ULL << n), S = (1ULL << m) - 1;
        while (S < lim) { if (is_canonical((uint32_t)S)) { if (ncanon == cap) { cap *= 2; canon = realloc(canon, cap * 4); } canon[ncanon++] = (uint32_t)S; } uint64_t c = S & -S, r = S + c; S = (((r ^ S) >> 2) / c) | r; }
        next_idx = 0;
        pthread_t t[64]; for (int i = 0; i < th; i++) pthread_create(&t[i], 0, worker, 0); for (int i = 0; i < th; i++) pthread_join(t[i], 0);
        int s1 = 0, s2 = 0; for (int i = 0; i < MAXS; i++) { if (hist1[i]) s1 = i; if (hist2[i]) s2 = i; }
        printf("m=%d canonA=%ld PLmax=%d PL*max=%d | hist PL:", m, ncanon, s1, s2);
        for (int i = 1; i <= s1; i++) printf(" %lld", hist1[i]);
        printf(" | hist PL*:"); for (int i = 1; i <= s2; i++) printf(" %lld", hist2[i]);
        printf("\n"); fflush(stdout); free(canon);
    }
    return 0;
}
