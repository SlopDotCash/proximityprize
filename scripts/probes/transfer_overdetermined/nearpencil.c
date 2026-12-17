/*
 * nearpencil.c -- characteristic-0 near-pencils on mu_n (n = 32), exact.
 *
 * For disjoint d-subsets B, C of Z/n and x outside B u C, the value R(x) = Z_C(zeta^x)/Z_B(zeta^x)
 * in Q(zeta_n) is zeta^T * prod_r eps_r^{E_r}, eps_r = 1 - zeta^r (r odd < n/2), with an exact
 * integer vector E and T mod n (dyadic factorisation, as in pog.py).  The eps_r are
 * multiplicatively independent modulo roots of unity, so R(x) = R(y) in Q(zeta) iff
 * (E, T)(x) = (E, T)(y).
 *
 * A near-pencil of defect k is (B, C, A') with |A'| = d - k on which R is constant in
 * characteristic 0 (and A' maximal).  This program lists every (B, C, A') with |A'| >= d - K
 * (K given), B over representatives of d-subsets under x -> u x + t (u odd) read from stdin,
 * C over all d-subsets of the complement.  Classes of size d are characteristic-0 pencils and
 * are reported with tag P; classes of size d - k, 1 <= k <= K, with tag N<k>.
 * Output lines: "<tag> Bmask Cmask A'mask" (hex).
 * Usage: ./nearpencil n d K threads < breps.txt      (n <= 32)
 * Build: gcc -O3 -march=native -pthread -o nearpencil nearpencil.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

#define MAXN 32
#define MAXM 8
static int n, d, K, m, nthreads;
static int VEC[MAXN][MAXM + 1]; /* VEC[t][0..m-1] exponent vector of 1 - zeta^t, VEC[t][m] torsion */
static uint32_t *breps; static long nb; static long next_b = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t omtx = PTHREAD_MUTEX_INITIALIZER;

static void build_table(void) {
    int R[MAXM], idx[MAXN];
    m = n / 4;
    for (int i = 0; i < m; i++) { R[i] = 2 * i + 1; idx[2 * i + 1] = i; }
    for (int t = 1; t < n; t++) {
        int a = 0, u = t;
        while (u % 2 == 0) { u /= 2; a++; }
        int step = n >> a;
        memset(VEC[t], 0, sizeof(VEC[t]));
        int tor = 0;
        for (int i = 0; i < (1 << a); i++) {
            int w = (u + i * step) % n;
            if (w < n / 2) VEC[t][idx[w]]++;
            else { int w2 = n - w; VEC[t][idx[w2]]++; tor = (tor + n / 2 - w2) % n; }
        }
        VEC[t][m] = tor;
    }
}

typedef struct { int v[MAXM + 1]; int x; } key_t2;

static int keycmp(const void *a, const void *b) {
    const key_t2 *p = a, *q = b;
    for (int i = 0; i <= m; i++) if (p->v[i] != q->v[i]) return p->v[i] < q->v[i] ? -1 : 1;
    return 0;
}

static void leaf(uint32_t B, uint32_t C, int S[MAXN][MAXM + 1], int EB[MAXN][MAXM + 1]) {
    key_t2 keys[MAXN]; int nk = 0;
    for (int x = 0; x < n; x++) {
        if ((B >> x) & 1 || (C >> x) & 1) continue;
        for (int i = 0; i < m; i++) keys[nk].v[i] = S[x][i] - EB[x][i];
        keys[nk].v[m] = ((S[x][m] - EB[x][m]) % n + n) % n;
        keys[nk].x = x; nk++;
    }
    qsort(keys, nk, sizeof(key_t2), keycmp);
    int i = 0;
    while (i < nk) {
        int j = i + 1;
        while (j < nk && keycmp(&keys[i], &keys[j]) == 0) j++;
        int sz = j - i;
        if (sz >= d - K) {
            uint32_t A = 0;
            for (int t = i; t < j; t++) A |= 1u << keys[t].x;
            pthread_mutex_lock(&omtx);
            if (sz >= d) printf("P %x %x %x\n", B, C, A);
            else printf("N%d %x %x %x\n", d - sz, B, C, A);
            pthread_mutex_unlock(&omtx);
        }
        i = j;
    }
}

static void dfs(uint32_t B, uint32_t C, int start, int depth, int S[MAXN][MAXM + 1], int EB[MAXN][MAXM + 1]) {
    if (depth == d) { leaf(B, C, S, EB); return; }
    for (int c = start; c <= n - (d - depth); c++) {
        if ((B >> c) & 1) continue;
        for (int x = 0; x < n; x++) {
            if (x == c) continue;
            int t = ((c - x) % n + n) % n;
            for (int i = 0; i <= m; i++) S[x][i] += VEC[t][i];
        }
        dfs(B, C | (1u << c), c + 1, depth + 1, S, EB);
        for (int x = 0; x < n; x++) {
            if (x == c) continue;
            int t = ((c - x) % n + n) % n;
            for (int i = 0; i <= m; i++) S[x][i] -= VEC[t][i];
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    static __thread int S[MAXN][MAXM + 1], EB[MAXN][MAXM + 1];
    for (;;) {
        pthread_mutex_lock(&mtx);
        long k = next_b++;
        pthread_mutex_unlock(&mtx);
        if (k >= nb) break;
        uint32_t B = breps[k];
        memset(EB, 0, sizeof(EB)); memset(S, 0, sizeof(S));
        for (int x = 0; x < n; x++) for (int b = 0; b < n; b++) {
            if (!((B >> b) & 1) || b == x) continue;
            int t = ((b - x) % n + n) % n;
            for (int i = 0; i <= m; i++) EB[x][i] += VEC[t][i];
        }
        dfs(B, 0, 0, 0, S, EB);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: nearpencil n d K threads < breps\n"); return 1; }
    n = atoi(argv[1]); d = atoi(argv[2]); K = atoi(argv[3]); nthreads = atoi(argv[4]);
    build_table();
    long cap = 1 << 20; breps = malloc(cap * sizeof(uint32_t)); nb = 0;
    unsigned int v;
    while (scanf("%x", &v) == 1) { if (nb == cap) { cap *= 2; breps = realloc(breps, cap * sizeof(uint32_t)); } breps[nb++] = v; }
    pthread_t th[64];
    for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    printf("# done n=%d d=%d K=%d breps=%ld\n", n, d, K, nb);
    return 0;
}
