/*
 * cbsearch.c -- search for three-fibre configurations on mu_n (n <= 64) over F_p.
 *
 * For degree m and threshold rmin >= 2m+2, finds every (A1, A2, hyperplane) with
 *   |A1| = a1 >= |A2| = a2,  a1 <= m,  a1 + a2 + h >= rmin,
 * where h = number of x outside A1 u A2 with Z_{A1}(x) U(x) = Z_{A2}(x) V(x) for a common
 * nonzero (U,V), deg U <= m-a1, deg V <= m-a2.  (WLOG fibre sizes a1 >= a2 >= a3 by a
 * Moebius change of target; every configuration with r >= rmin has a profile of that form.)
 * A1 runs over a list of orbit representatives read from a file (affine group i -> t i + b,
 * t odd; valid for characteristic-0 configurations), A2 over all subsets of the complement.
 *
 * Output lines:  HIT a1 a2 h  A1mask A2mask A3mask   (masks in hex, bit i = exponent i)
 * Post-processing (verification in characteristic 0, gcd reduction) is done in Python.
 *
 * usage: cbsearch n m rmin p g repfile start end [a1only]
 *   p prime = 1 mod n (p < 2^31), g element of exact order n mod p.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
typedef int64_t i64;
static u64 P;
static int N, M, RMIN;
static u64 pts[64];
static u64 pw[64][40];      /* pw[i][j] = x_i^j */

static inline u64 mulm(u64 a, u64 b) { return (a * b) % P; }
static inline u64 subm(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
static u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static inline u64 invm(u64 a) { return powm(a, P - 2); }

static long long nleaf = 0, nhit = 0;

/* rank / kernel of a (D-1) x D matrix: returns 1 and normal w if rank D-1 */
static int normal_vec(int D, u64 rows[][8], int nr, u64 *w) {
    u64 A[8][8];
    int i, j, r, c;
    for (i = 0; i < nr; i++) for (j = 0; j < D; j++) A[i][j] = rows[i][j];
    int piv[8], rk = 0;
    for (c = 0; c < D && rk < nr; c++) {
        int pr = -1;
        for (r = rk; r < nr; r++) if (A[r][c]) { pr = r; break; }
        if (pr < 0) continue;
        if (pr != rk) for (j = 0; j < D; j++) { u64 t = A[pr][j]; A[pr][j] = A[rk][j]; A[rk][j] = t; }
        u64 iv = invm(A[rk][c]);
        for (j = 0; j < D; j++) A[rk][j] = mulm(A[rk][j], iv);
        for (r = 0; r < nr; r++) if (r != rk && A[r][c]) {
            u64 f = A[r][c];
            for (j = 0; j < D; j++) A[r][j] = subm(A[r][j], mulm(f, A[rk][j]));
        }
        piv[rk++] = c;
    }
    if (rk != D - 1) return 0;
    /* free column */
    int isp[8] = {0};
    for (i = 0; i < rk; i++) isp[piv[i]] = 1;
    int fc = -1;
    for (j = 0; j < D; j++) if (!isp[j]) { fc = j; break; }
    for (j = 0; j < D; j++) w[j] = 0;
    w[fc] = 1;
    for (i = 0; i < rk; i++) w[piv[i]] = (P - A[i][fc]) % P;
    return 1;
}

/* current state */
static int a1, a2, u, v, D, a3min;
static uint64_t A1mask;
static int X1[64], nX1;           /* complement of A1 */
static u64 g1[64];                /* Z_A1(x_i) */
static u64 g2[64];                /* Z_A2(x_i) running */
static int inA2[64];

static void leaf(uint64_t A2mask) {
    nleaf++;
    int rem[64], s = 0, i, j;
    for (i = 0; i < nX1; i++) if (!inA2[X1[i]]) rem[s++] = X1[i];
    if (s < a3min) return;
    int k = s - a3min;               /* allowed off-hyperplane points */
    int lim = k + D - 1; if (lim > s) lim = s;
    if (D == 2) {
        /* ratio g1/g2 constant on >= a3min points; report every such class */
        uint64_t done = 0;
        for (i = 0; i < k + 1 && i < s; i++) {
            int xi = rem[i];
            if ((done >> xi) & 1) continue;
            int cnt = 0; uint64_t m3 = 0;
            for (j = 0; j < s; j++) {
                int xj = rem[j];
                if (mulm(g1[xi], g2[xj]) == mulm(g1[xj], g2[xi])) { cnt++; m3 |= 1ULL << xj; }
            }
            done |= m3;
            if (cnt >= a3min) {
                nhit++;
                printf("HIT %d %d %d %llx %llx %llx\n", a1, a2, cnt, (unsigned long long)A1mask,
                       (unsigned long long)A2mask, (unsigned long long)m3);
                fflush(stdout);
            }
        }
        return;
    }
    /* build vectors */
    u64 L[64][8];
    for (i = 0; i < s; i++) {
        int x = rem[i];
        for (j = 0; j <= u; j++) L[i][j] = mulm(g1[x], pw[x][j]);
        for (j = 0; j <= v; j++) L[i][u + 1 + j] = (P - mulm(g2[x], pw[x][j])) % P;
    }
    /* enumerate (D-1)-subsets of the first lim vectors */
    int idx[8];
    int t = D - 1;
    for (i = 0; i < t; i++) idx[i] = i;
    while (1) {
        u64 rows[8][8], w[8];
        for (i = 0; i < t; i++) for (j = 0; j < D; j++) rows[i][j] = L[idx[i]][j];
        if (normal_vec(D, rows, t, w)) {
            int cnt = 0, off = 0; uint64_t m3 = 0;
            for (i = 0; i < s; i++) {
                u64 dot = 0;
                for (j = 0; j < D; j++) dot = (dot + mulm(L[i][j], w[j])) % P;
                if (dot == 0) { cnt++; m3 |= 1ULL << rem[i]; }
                else if (++off > k) break;
            }
            if (cnt >= a3min && off <= k) {
                nhit++;
                printf("HIT %d %d %d %llx %llx %llx\n", a1, a2, cnt, (unsigned long long)A1mask,
                       (unsigned long long)A2mask, (unsigned long long)m3);
                fflush(stdout);
            }
        }
        /* next combination */
        int pos = t - 1;
        while (pos >= 0 && idx[pos] == lim - t + pos) pos--;
        if (pos < 0) break;
        idx[pos]++;
        for (i = pos + 1; i < t; i++) idx[i] = idx[i - 1] + 1;
    }
}

static void dfs(int start, int depth, uint64_t A2mask) {
    if (depth == a2) { leaf(A2mask); return; }
    int i, j;
    /* need a2 - depth more elements from X1[start..] */
    for (i = start; i <= nX1 - (a2 - depth); i++) {
        int b = X1[i];
        u64 save[64];
        for (j = 0; j < nX1; j++) { int x = X1[j]; save[x] = g2[x]; g2[x] = mulm(g2[x], subm(pts[x], pts[b])); }
        inA2[b] = 1;
        dfs(i + 1, depth + 1, A2mask | (1ULL << b));
        inA2[b] = 0;
        for (j = 0; j < nX1; j++) { int x = X1[j]; g2[x] = save[x]; }
    }
}

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: cbsearch n m rmin p g repfile start end [a1only]\n"); return 1; }
    N = atoi(argv[1]); M = atoi(argv[2]); RMIN = atoi(argv[3]);
    P = strtoull(argv[4], 0, 10);
    u64 g = strtoull(argv[5], 0, 10);
    const char *repfile = argv[6];
    long start = atol(argv[7]), end = atol(argv[8]);
    int a1only = argc > 9 ? atoi(argv[9]) : -1;
    int i, j;
    for (i = 0; i < N; i++) pts[i] = powm(g, i);
    for (i = 0; i < N; i++) { pw[i][0] = 1; for (j = 1; j < 40; j++) pw[i][j] = mulm(pw[i][j - 1], pts[i]); }
    FILE *f = fopen(repfile, "r");
    if (!f) { perror("repfile"); return 1; }
    char line[256];
    long idx = 0;
    while (fgets(line, sizeof line, f)) {
        unsigned long long mask;
        if (sscanf(line, "%llx", &mask) != 1) continue;
        if (idx < start || idx >= end) { idx++; continue; }
        idx++;
        A1mask = mask;
        a1 = __builtin_popcountll(mask);
        if (a1only >= 0 && a1 != a1only) continue;
        if (a1 > M) continue;
        nX1 = 0;
        for (i = 0; i < N; i++) if (!((mask >> i) & 1)) X1[nX1++] = i;
        for (i = 0; i < N; i++) {
            u64 val = 1;
            for (j = 0; j < N; j++) if ((mask >> j) & 1) val = mulm(val, subm(pts[i], pts[j]));
            g1[i] = val;
        }
        int a2min = (RMIN - a1 + 1) / 2;
        if (a2min < 1) a2min = 1;
        for (a2 = a2min; a2 <= a1; a2++) {
            u = M - a1; v = M - a2; D = u + v + 2;
            a3min = RMIN - a1 - a2;
            if (a3min < D) a3min = D;
            if (D > 8) continue;
            for (i = 0; i < N; i++) { g2[i] = 1; inA2[i] = 0; }
            dfs(0, 0, 0);
        }
    }
    fclose(f);
    fprintf(stderr, "done leaves=%lld hits=%lld\n", nleaf, nhit);
    printf("DONE leaves=%lld hits=%lld\n", nleaf, nhit);
    return 0;
}
