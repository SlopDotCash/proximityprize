/*
 * penum.c -- exhaustive census of split pencils with three full fibres on mu_n in F_p.
 *
 * A pencil is a triple (A,B,C) of pairwise disjoint d-subsets of Z/n (exponents: point i <-> g^i)
 * such that the monic locators Z_A, Z_B, Z_C are linearly dependent over F_p, equivalently
 * Z_B/Z_A takes one common value on the d points of C.
 *
 * Method (exact, log domain): fix a generator h of F_p^*, store L[x][y] = log_h(g^x - g^y).
 * For every A that is lexicographically minimal in its dihedral orbit (rotations i->i+s,
 * reflections i->s-i) and every d-subset B of the complement, maintain
 *     Q[x] = sum_{b in B} L[x][b] - sum_{a in A} L[x][a]   (mod p-1),  x not in A,
 * i.e. the discrete log of Z_B(x)/Z_A(x).  A pencil through (A,B) is a value taken by Q on exactly
 * d points of the complement of A u B (a value cannot be taken more than d times).  Every pencil
 * class is met at least once (move one of its fibres to dihedral-canonical form).  Output: one line
 * per hit "A B C" as hexadecimal bit masks; duplicates (the same class met through several fibres or
 * through both B and C) are removed by the Python post-processor (pencil_tools.py).
 *
 * Usage: ./penum n d p threads [affine] > out.txt   (n <= 32, 3d <= n, p prime, n | p-1, p < 2^31)
 * With "affine", A runs over representatives under x -> u x + s (u odd): this finds every class
 * of characteristic-0 pencils (Galois-stable) about n/2 times faster, but may miss accidents.
 * Build: gcc -O3 -march=native -pthread -o penum penum.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static int n, d;
static uint64_t p, pm1;
static uint32_t L[32][32];      /* L[x][y] = log(g^x - g^y), x != y; L[x][x] = 0 */
static uint32_t *canonA;        /* list of canonical A masks */
static long ncanon;
static long next_idx = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static long total_hits = 0;

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (unsigned __int128)a * b % m; }
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}

/* factor p-1 (small) */
static uint64_t fac[64]; static int nfac = 0;
static void factor(uint64_t x) {
    for (uint64_t q = 2; q * q <= x; q++) if (x % q == 0) { fac[nfac++] = q; while (x % q == 0) x /= q; }
    if (x > 1) fac[nfac++] = x;
}
static int is_primitive(uint64_t h) {
    for (int i = 0; i < nfac; i++) if (powmod(h, pm1 / fac[i], p) == 1) return 0;
    return 1;
}

/* discrete log by baby-step giant-step with a hash table */
static uint64_t *bs_key; static uint32_t *bs_val; static uint64_t bs_size, bs_m; static uint64_t hgen;
static void bsgs_init(void) {
    bs_m = 1; while (bs_m * bs_m < pm1) bs_m++;
    bs_size = 1; while (bs_size < 4 * bs_m) bs_size <<= 1;
    bs_key = malloc(bs_size * sizeof(uint64_t)); bs_val = malloc(bs_size * sizeof(uint32_t));
    for (uint64_t i = 0; i < bs_size; i++) bs_key[i] = 0;
    uint64_t cur = 1;
    for (uint64_t j = 0; j < bs_m; j++) {
        uint64_t hsh = (cur * 0x9E3779B97F4A7C15ULL) & (bs_size - 1);
        while (bs_key[hsh] != 0 && bs_key[hsh] != cur) hsh = (hsh + 1) & (bs_size - 1);
        if (bs_key[hsh] == 0) { bs_key[hsh] = cur; bs_val[hsh] = (uint32_t)j; }
        cur = mulmod(cur, hgen, p);
    }
}
static uint64_t dlog(uint64_t y) {
    uint64_t factor_ = powmod(powmod(hgen, bs_m, p), pm1 - 1, p); /* h^{-m} */
    uint64_t cur = y;
    for (uint64_t i = 0; i <= bs_m; i++) {
        uint64_t hsh = (cur * 0x9E3779B97F4A7C15ULL) & (bs_size - 1);
        while (bs_key[hsh] != 0) {
            if (bs_key[hsh] == cur) return (i * bs_m + bs_val[hsh]) % pm1;
            hsh = (hsh + 1) & (bs_size - 1);
        }
        cur = mulmod(cur, factor_, p);
    }
    fprintf(stderr, "dlog failed\n"); exit(1);
}

static uint32_t rotl(uint32_t m, int s) { /* rotate within n bits */
    uint32_t full = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);
    s %= n; if (s == 0) return m;
    return ((m << s) | (m >> (n - s))) & full;
}
static uint32_t reflect(uint32_t m) { /* i -> -i mod n */
    uint32_t r = 0;
    for (int i = 0; i < n; i++) if (m >> i & 1) r |= 1u << ((n - i) % n);
    return r;
}
/* canonical = numerically smallest mask in dihedral orbit (bit 0 = exponent 0) */
static int is_canonical(uint32_t m) {
    uint32_t rm = reflect(m);
    for (int s = 0; s < n; s++) {
        if (rotl(m, s) < m) return 0;
        if (rotl(rm, s) < m) return 0;
    }
    return 1;
}

#include <immintrin.h>
static inline uint32_t eqmask(const __m256i *q, uint32_t v) {
    __m256i b = _mm256_set1_epi32((int)v);
    uint32_t m = 0;
    for (int i = 0; i < 4; i++) {
        __m256i e = _mm256_cmpeq_epi32(q[i], b);
        m |= (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(e)) << (8 * i);
    }
    return m;
}
/* affine mode: canonical under x -> u x + s (u odd).  Valid for characteristic-0 pencils only,
   which are stable under the Galois action zeta -> zeta^u; accidental F_p pencils may be missed. */
static int affine_mode = 0;
static uint32_t mulmask(uint32_t m, int u) {
    uint32_t r = 0;
    for (uint32_t t = m; t; t &= t - 1) { int i = __builtin_ctz(t); r |= 1u << ((u * i) % n); }
    return r;
}
static int is_canonical_affine(uint32_t m) {
    for (int u = 1; u < n; u += 2) {
        uint32_t mu = mulmask(m, u);
        for (int s = 0; s < n; s++) if (rotl(mu, s) < m) return 0;
    }
    return 1;
}

static void *worker(void *arg) {
    (void)arg;
    __m256i q[4];
    __m256i LA[32][4], NA[32][4];
    uint32_t qs[32] __attribute__((aligned(32)));
    int comp[32];
    char out[256];
    __m256i vpm1 = _mm256_set1_epi32((int)(uint32_t)pm1);
    /* block size: smallest t with ceil(R/t) <= d, R = n-2d */
    int Rfix = n - 2 * d, tblk = 1;
    while ((Rfix + tblk - 1) / tblk > d) tblk++;
    int nblk = (Rfix + tblk - 1) / tblk;
    for (;;) {
        long idx;
        pthread_mutex_lock(&mtx); idx = next_idx++; pthread_mutex_unlock(&mtx);
        if (idx >= ncanon) break;
        uint32_t A = canonA[idx];
        int nc = 0;
        for (int x = 0; x < n; x++) if (!(A >> x & 1)) comp[nc++] = x;
        uint32_t valid = (nc == 32) ? 0xFFFFFFFFu : ((1u << nc) - 1);
        uint32_t tmp[32] __attribute__((aligned(32)));
        for (int k = 0; k < 32; k++) {
            uint32_t v = 0;
            if (k < nc) { uint64_t s = 0; int x = comp[k]; for (int a = 0; a < n; a++) if (A >> a & 1) s += L[x][a]; v = (uint32_t)((pm1 - (s % pm1)) % pm1); }
            tmp[k] = v;
        }
        for (int i = 0; i < 4; i++) q[i] = _mm256_load_si256((__m256i *)(tmp + 8 * i));
        for (int y = 0; y < nc; y++) {
            uint32_t c1[32] __attribute__((aligned(32))), c2[32] __attribute__((aligned(32)));
            for (int k = 0; k < 32; k++) {
                uint32_t v = (k < nc) ? L[comp[k]][comp[y]] : 0;
                c1[k] = v; c2[k] = v ? (uint32_t)(pm1 - v) : 0;
            }
            for (int i = 0; i < 4; i++) { LA[y][i] = _mm256_load_si256((__m256i *)(c1 + 8 * i)); NA[y][i] = _mm256_load_si256((__m256i *)(c2 + 8 * i)); }
        }
        uint64_t cur = 0;
        uint64_t limit = 1ULL << nc;
        uint64_t S = (1ULL << d) - 1;
        int rest = nc - d;
        (void)rest;
        while (S < limit) {
            uint64_t rem = cur & ~S, add = S & ~cur;
            while (rem) { int b = __builtin_ctzll(rem); rem &= rem - 1;
                for (int i = 0; i < 4; i++) { __m256i v = _mm256_add_epi32(q[i], NA[b][i]); q[i] = _mm256_min_epu32(v, _mm256_sub_epi32(v, vpm1)); } }
            while (add) { int b = __builtin_ctzll(add); add &= add - 1;
                for (int i = 0; i < 4; i++) { __m256i v = _mm256_add_epi32(q[i], LA[b][i]); q[i] = _mm256_min_epu32(v, _mm256_sub_epi32(v, vpm1)); } }
            cur = S;
            for (int i = 0; i < 4; i++) _mm256_store_si256((__m256i *)(qs + 8 * i), q[i]);
            uint32_t avail = valid & ~(uint32_t)S;
            /* Exact pigeonhole filter.  The rest R = n-2d values are split into consecutive blocks
               of size t (fixed per run).  A value of multiplicity d either has two copies inside one
               block, or (only possible when the number of blocks equals d) one copy in every block,
               in particular in the first block.  Candidates: values with an equal pair inside a
               block, plus the first block when nblk == d.  Each candidate is counted exactly. */
            uint32_t rv[32]; int rk[32]; int R = 0;
            for (uint32_t a2 = avail; a2; a2 &= a2 - 1) { int k = __builtin_ctz(a2); rk[R] = k; rv[R++] = qs[k]; }
            int ncand = 0; uint32_t candv[64];
            for (int s0 = 0; s0 < R; s0 += tblk) {
                int e0 = s0 + tblk < R ? s0 + tblk : R;
                for (int i = s0; i < e0; i++) for (int j = i + 1; j < e0; j++)
                    if (rv[i] == rv[j] && ncand < 60) candv[ncand++] = rv[i];
            }
            if (nblk == d) for (int i = 0; i < tblk && i < R; i++) candv[ncand++] = rv[i];
            uint32_t covered = 0;
            for (int ci = 0; ci < ncand; ci++) {
                uint32_t v = candv[ci];
                uint32_t m = eqmask(q, v) & avail;
                if (m & covered) continue;
                covered |= m;
                int cnt = __builtin_popcount(m);
                if (cnt >= d) {
                    if (cnt > d) { fprintf(stderr, "impossible multiplicity\n"); exit(1); }
                    uint32_t Bm = 0, Cmask = 0;
                    for (int j = 0; j < nc; j++) { if (S >> j & 1) Bm |= 1u << comp[j]; if (m >> j & 1) Cmask |= 1u << comp[j]; }
                    if (Bm < Cmask) {
                        snprintf(out, sizeof out, "%x %x %x\n", A, Bm, Cmask);
                        pthread_mutex_lock(&mtx); fputs(out, stdout); total_hits++; pthread_mutex_unlock(&mtx);
                    }
                }
            }
            (void)rk;
            uint64_t c = S & -S, r = S + c;
            S = (((r ^ S) >> 2) / c) | r;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    char *end = NULL;
    long n_in = 0, d_in = 0, th_in = 0;
    unsigned long long p_in = 0;
    int ok = argc == 5 || (argc == 6 && !strcmp(argv[5], "affine"));
    if (ok) { n_in = strtol(argv[1], &end, 10); ok = end != argv[1] && *end == '\0'; }
    if (ok) { d_in = strtol(argv[2], &end, 10); ok = end != argv[2] && *end == '\0'; }
    if (ok) { p_in = strtoull(argv[3], &end, 10); ok = end != argv[3] && *end == '\0' && argv[3][0] != '-'; }
    if (ok) { th_in = strtol(argv[4], &end, 10); ok = end != argv[4] && *end == '\0'; }
    if (!ok || n_in < 2 || n_in > 32 || d_in < 1 || 3 * d_in > n_in || p_in < 3 || p_in >= (1ULL << 31) || th_in < 1 || th_in > 64 || (p_in - 1) % (unsigned long long)n_in) { fprintf(stderr, "usage: penum n d p threads [affine] (2 <= n <= 32, 1 <= d, 3d <= n, n | p-1, 3 <= p < 2^31, 1 <= threads <= 64)\n"); return 2; }
    n = (int)n_in; d = (int)d_in; p = p_in; int th = (int)th_in;
    if (argc == 6) affine_mode = 1;
    pm1 = p - 1;
    factor(pm1);
    /* generator of mu_n: same choice as transfer_identities/pencil_lib.gen_mu */
    uint64_t g = 0;
    for (uint64_t a = 2; a < p; a++) { uint64_t x = powmod(a, pm1 / n, p); if (powmod(x, n / 2, p) != 1) { g = x; break; } }
    for (uint64_t a = 2; a < p; a++) if (is_primitive(a)) { hgen = a; break; }
    bsgs_init();
    uint64_t pts[32];
    for (int i = 0; i < n; i++) pts[i] = powmod(g, i, p);
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++)
        L[x][y] = (x == y) ? 0 : (uint32_t)dlog((pts[x] + p - pts[y]) % p);
    /* canonical A list */
    long cap = 1 << 20; canonA = malloc(cap * sizeof(uint32_t)); ncanon = 0;
    uint64_t lim = (n == 32) ? (1ULL << 32) : (1ULL << n);
    uint64_t S = (1ULL << d) - 1;
    while (S < lim) {
        if (affine_mode ? is_canonical_affine((uint32_t)S) : is_canonical((uint32_t)S)) { if (ncanon == cap) { cap *= 2; canonA = realloc(canonA, cap * sizeof(uint32_t)); } canonA[ncanon++] = (uint32_t)S; }
        uint64_t c = S & -S, r = S + c; S = (((r ^ S) >> 2) / c) | r;
    }
    printf("# n=%d d=%d p=%llu g=%llu h=%llu canonicalA=%ld mode=%s\n", n, d, (unsigned long long)p, (unsigned long long)g, (unsigned long long)hgen, ncanon, affine_mode ? "affine" : "dihedral");
    fflush(stdout);
    pthread_t t[64];
    for (int i = 0; i < th; i++) pthread_create(&t[i], NULL, worker, NULL);
    for (int i = 0; i < th; i++) pthread_join(t[i], NULL);
    printf("# done hits=%ld\n", total_hits);
    return 0;
}
