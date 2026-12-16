/*
 * cbsearch4.c -- cbsearch3 plus pigeonhole fast rejection at D = 2, 3 leaves.
 * (cbsearch3.c: cbsearch2 with the ratio rho = Z_A1/Z_A2 maintained incrementally in the DFS
 *                (no inversions at the leaves); optional a2 range for work splitting.
 *
 * Search over F_P (P = 2013265921 = 15*2^27+1, compile-time constant) for three-fibre
 * configurations on mu_n with r >= rmin at degree <= m:
 *   A1 (orbit representative, |A1| = a1 <= m), A2 subset of the complement (|A2| = a2 <= a1),
 *   third fibre = points x outside A1 u A2 with Z_A1(x) U(x) = Z_A2(x) V(x),
 *   deg U <= u = m - a1, deg V <= v = m - a2,  need >= a3min = rmin - a1 - a2 such x.
 * With rho(x) = Z_A1(x)/Z_A2(x) the condition is rho(x) = V(x)/U(x):
 *   D = u+v+2 = 2 : rho constant            (sort rho)
 *   D = 3 (u=0)   : rho on a line           (anchor point + sorted slopes)
 *   D = 4, u = 0  : rho on a parabola        (anchor pair + sorted second divided differences)
 *   otherwise     : general hyperplane pencil through D-2 anchors, hashed by P^1 parameter.
 * Anchors are taken among the first k+D-2 remaining points, k = s - a3min = number of points
 * allowed off the hypersurface (pigeonhole: at least D-2 anchors of every solution are there).
 *
 * usage: cbsearch4 n m rmin g repfile start end [a2lo a2hi]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <errno.h>
#include <ctype.h>

#define P 2013265921ULL
typedef uint64_t u64;
static int N, M, RMIN;
static u64 pts[64], pw[64][40], invd[64][64];

static inline u64 mulm(u64 a, u64 b) { return (a * b) % P; }
static inline u64 subm(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
static inline u64 addm(u64 a, u64 b) { u64 c = a + b; return c >= P ? c - P : c; }
static u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static inline u64 invm(u64 a) { return powm(a, P - 2); }

static long long nleaf = 0, nhit = 0;
static int a1, a2, u, v, D, a3min;
static u64 A1mask;
static int X1[64], nX1;
static u64 g1[64], rho_run[64];
static int inA2[64];

static int cmpu64(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? -1 : x > y; }

static void sort_small(u64 *a, int n) {
    for (int i = 1; i < n; i++) { u64 t = a[i]; int j = i - 1; while (j >= 0 && a[j] > t) { a[j + 1] = a[j]; j--; } a[j + 1] = t; }
}

static void report(u64 A2mask, int cnt, u64 m3) {
    nhit++;
    printf("HIT %d %d %d %llx %llx %llx\n", a1, a2, cnt, (unsigned long long)A1mask,
           (unsigned long long)A2mask, (unsigned long long)m3);
    fflush(stdout);
}

/* keys: value*64 + local index; find runs of equal value of length >= need, report with base mask */
static void runs(u64 *keys, int nk, int need, const int *rem, u64 basemask, int basecnt, u64 A2mask) {
    sort_small(keys, nk);
    int i = 0;
    while (i < nk) {
        int j = i;
        while (j + 1 < nk && (keys[j + 1] >> 6) == (keys[i] >> 6)) j++;
        int len = j - i + 1;
        if (len >= need) {
            u64 m3 = basemask;
            for (int t = i; t <= j; t++) m3 |= 1ULL << rem[keys[t] & 63];
            report(A2mask, basecnt + len, m3);
        }
        i = j + 1;
    }
}

/* general D: anchors = (D-2)-subset; 2-dim orthogonal complement basis w1,w2 */
static int complement2(int D, u64 rows[][8], int nr, u64 w[2][8]) {
    u64 A[8][8]; int i, j, r, c;
    for (i = 0; i < nr; i++) for (j = 0; j < D; j++) A[i][j] = rows[i][j];
    int piv[8], rk = 0;
    for (c = 0; c < D && rk < nr; c++) {
        int pr = -1;
        for (r = rk; r < nr; r++) if (A[r][c]) { pr = r; break; }
        if (pr < 0) continue;
        if (pr != rk) for (j = 0; j < D; j++) { u64 t = A[pr][j]; A[pr][j] = A[rk][j]; A[rk][j] = t; }
        u64 iv = invm(A[rk][c]);
        for (j = 0; j < D; j++) A[rk][j] = mulm(A[rk][j], iv);
        for (r = 0; r < nr; r++) if (r != rk && A[r][c]) { u64 f = A[r][c]; for (j = 0; j < D; j++) A[r][j] = subm(A[r][j], mulm(f, A[rk][j])); }
        piv[rk++] = c;
    }
    if (rk != nr) return 0;
    int isp[8] = {0}; for (i = 0; i < rk; i++) isp[piv[i]] = 1;
    int nf = 0;
    for (j = 0; j < D; j++) if (!isp[j]) {
        if (nf >= 2) return 0;
        for (int t = 0; t < D; t++) w[nf][t] = 0;
        w[nf][j] = 1;
        for (i = 0; i < rk; i++) w[nf][piv[i]] = (P - A[i][j]) % P;
        nf++;
    }
    return nf == 2;
}

static void leaf(u64 A2mask) {
    nleaf++;
    int rem[64], s = 0, i, j;
    for (i = 0; i < nX1; i++) if (!inA2[X1[i]]) rem[s++] = X1[i];
    if (s < a3min) return;
    int k = s - a3min;
    u64 rho[64];
    for (i = 0; i < s; i++) rho[i] = rho_run[rem[i]];
    u64 keys[64];
    if (D == 2) {
        /* fast rejection: a class of size >= s-k meets every (k+2)-set twice */
        if (k + 2 <= s) {
            int rep = 0;
            for (i = 0; i < k + 2 && !rep; i++) for (j = i + 1; j < k + 2; j++) if (rho[i] == rho[j]) { rep = 1; break; }
            if (!rep) return;
        }
        for (i = 0; i < s; i++) keys[i] = rho[i] * 64 + i;
        runs(keys, s, a3min, rem, 0, 0, A2mask);
        return;
    }
    if (D == 3 && u == 0) {
        int lim = k + 1; if (lim > s) lim = s;
        for (i = 0; i < lim; i++) {
            int nk = 0, xi = rem[i];
            /* fast rejection: if xi is on a line with >= s-k points, among any k+2 other points
               two lie on it, i.e. two of their slopes from xi coincide */
            if (k + 3 <= s) {
                u64 sl[64]; int c = 0, rep = 0;
                for (j = 0; j < s && c < k + 2; j++) if (j != i) sl[c++] = mulm(subm(rho[j], rho[i]), invd[xi][rem[j]]);
                for (int q = 0; q < c && !rep; q++) for (int w = q + 1; w < c; w++) if (sl[q] == sl[w]) { rep = 1; break; }
                if (!rep) continue;
            }
            for (j = 0; j < s; j++) if (j != i) keys[nk++] = mulm(subm(rho[j], rho[i]), invd[xi][rem[j]]) * 64 + j;
            runs(keys, nk, a3min - 1, rem, 1ULL << xi, 1, A2mask);
        }
        return;
    }
    if (D == 4 && u == 0) {
        int lim = k + 2; if (lim > s) lim = s;
        for (i = 0; i < lim; i++) {
            int xi = rem[i];
            u64 d1[64];
            for (j = 0; j < s; j++) if (j != i) d1[j] = mulm(subm(rho[j], rho[i]), invd[xi][rem[j]]);
            for (int jj = i + 1; jj < lim; jj++) {
                int xj = rem[jj], nk = 0;
                for (int z = 0; z < s; z++) if (z != i && z != jj) keys[nk++] = mulm(subm(d1[z], d1[jj]), invd[xj][rem[z]]) * 64 + z;
                runs(keys, nk, a3min - 2, rem, (1ULL << xi) | (1ULL << xj), 2, A2mask);
            }
        }
        return;
    }
    /* general */
    u64 L[64][8];
    for (i = 0; i < s; i++) {
        int x = rem[i];
        for (j = 0; j <= u; j++) L[i][j] = mulm(rho[i], pw[x][j]);
        for (j = 0; j <= v; j++) L[i][u + 1 + j] = (P - pw[x][j]) % P;
    }
    int t = D - 2, lim = k + D - 2; if (lim > s) lim = s;
    int idx[8];
    for (i = 0; i < t; i++) idx[i] = i;
    while (1) {
        u64 rows[8][8], w[2][8];
        u64 bm = 0;
        for (i = 0; i < t; i++) { for (j = 0; j < D; j++) rows[i][j] = L[idx[i]][j]; bm |= 1ULL << rem[idx[i]]; }
        if (complement2(D, rows, t, w)) {
            /* parameter of z: [L_z.w1 : L_z.w2] */
            u64 c1[64], c2[64]; int inspan = 0; u64 spanmask = 0; int cand[64], nc = 0;
            for (int z = 0; z < s; z++) {
                if ((bm >> rem[z]) & 1) continue;
                u64 d1 = 0, d2 = 0;
                for (j = 0; j < D; j++) { d1 = addm(d1, mulm(L[z][j], w[0][j])); d2 = addm(d2, mulm(L[z][j], w[1][j])); }
                if (d1 == 0 && d2 == 0) { inspan++; spanmask |= 1ULL << rem[z]; continue; }
                c1[nc] = d1; c2[nc] = d2; cand[nc++] = z;
            }
            int nk = 0;
            for (int q = 0; q < nc; q++) {
                u64 val = (c2[q] == 0) ? P : mulm(c1[q], invm(c2[q]));  /* P encodes infinity */
                keys[nk++] = val * 64 + cand[q];
            }
            int need = a3min - t - inspan;
            if (need < 1) need = 1;
            runs(keys, nk, need, rem, bm | spanmask, t + inspan, A2mask);
        }
        int pos = t - 1;
        while (pos >= 0 && idx[pos] == lim - t + pos) pos--;
        if (pos < 0) break;
        idx[pos]++;
        for (i = pos + 1; i < t; i++) idx[i] = idx[i - 1] + 1;
    }
}

static void dfs(int start, int depth, u64 A2mask) {
    if (depth == a2) { leaf(A2mask); return; }
    for (int i = start; i <= nX1 - (a2 - depth); i++) {
        int b = X1[i];
        u64 save[64];
        for (int j = i + 1; j < nX1; j++) { int x = X1[j]; save[j] = rho_run[x]; rho_run[x] = mulm(rho_run[x], invd[b][x]); }
        for (int j = 0; j < i; j++) { int x = X1[j]; save[j] = rho_run[x]; rho_run[x] = mulm(rho_run[x], invd[b][x]); }
        inA2[b] = 1;
        dfs(i + 1, depth + 1, A2mask | (1ULL << b));
        inA2[b] = 0;
        for (int j = 0; j < nX1; j++) if (j != i) rho_run[X1[j]] = save[j];
    }
}


static int parse_ll(const char *arg, long long *value) {
    if (!arg || !*arg) return 0;
    for (const char *q = arg; *q; q++) if (*q < '0' || *q > '9') return 0;
    char *end = NULL;
    errno = 0;
    long long v = strtoll(arg, &end, 10);
    if (errno || end == arg || *end != '\0') return 0;
    *value = v;
    return 1;
}
static long long skipped_d = 0;

int main(int argc, char **argv) {
    if (argc < 8 || argc > 10) { fprintf(stderr, "usage: cbsearch4 n m rmin g repfile start end [a2lo a2hi]\n"); return 1; }
    long long n_in, m_in, rmin_in, g_in, start_in, end_in, a2lo_in = 0, a2hi_in = 99;
    if (!parse_ll(argv[1], &n_in) || !parse_ll(argv[2], &m_in) ||
        !parse_ll(argv[3], &rmin_in) || !parse_ll(argv[4], &g_in) ||
        !parse_ll(argv[6], &start_in) || !parse_ll(argv[7], &end_in) ||
        (argc > 8 && !parse_ll(argv[8], &a2lo_in)) ||
        (argc > 9 && !parse_ll(argv[9], &a2hi_in))) {
        fprintf(stderr, "usage: cbsearch4 n m rmin g repfile start end [a2lo a2hi] (integers only)\n");
        return 1;
    }
    if (n_in < 2 || n_in > 64 || m_in < 0 || m_in > 64 ||
        rmin_in < 1 || rmin_in > 192 || g_in < 2 || (u64)g_in >= P ||
        start_in < 0 || end_in < start_in ||
        a2lo_in < 0 || a2hi_in < a2lo_in || a2hi_in > 99) {
        fprintf(stderr, "need 2<=n<=64, 0<=m<=64, 1<=rmin<=192, 2<=g<P, "
                        "0<=start<=end, 0<=a2lo<=a2hi<=99\n");
        return 1;
    }
    N = (int)n_in; M = (int)m_in; RMIN = (int)rmin_in;
    u64 g = (u64)g_in;
    const char *repfile = argv[5];
    long start = (long)start_in, end = (long)end_in;
    int a2lo_arg = (int)a2lo_in, a2hi_arg = (int)a2hi_in;
    int i, j;
    for (i = 0; i < N; i++) pts[i] = powm(g, i);
    if (powm(g, N) != 1) { fprintf(stderr, "bad g\n"); return 1; }
    for (i = 0; i < N; i++) for (j = i + 1; j < N; j++)
        if (pts[i] == pts[j]) { fprintf(stderr, "bad g: order is not n\n"); return 1; }
    for (i = 0; i < N; i++) { pw[i][0] = 1; for (j = 1; j < 40; j++) pw[i][j] = mulm(pw[i][j - 1], pts[i]); }
    for (i = 0; i < N; i++) for (j = 0; j < N; j++) invd[i][j] = (i == j) ? 0 : invm(subm(pts[j], pts[i]));
    FILE *f = fopen(repfile, "r");
    if (!f) { perror("repfile"); return 1; }
    char line[256]; long idx = 0;
    while (fgets(line, sizeof line, f)) {
        size_t len = strlen(line);
        if (len == sizeof line - 1 && line[len - 1] != '\n' && !feof(f)) {
            fprintf(stderr, "repfile line too long\n"); fclose(f); return 1;
        }
        char *q = line;
        while (*q && isspace((unsigned char)*q)) q++;
        if (!*q) continue;
        char *endp = NULL;
        errno = 0;
        unsigned long long mask = strtoull(q, &endp, 16);
        while (endp && *endp && isspace((unsigned char)*endp)) endp++;
        if (errno || endp == q || (endp && *endp)) {
            fprintf(stderr, "repfile: malformed mask line %ld\n", idx);
            fclose(f); return 1;
        }
        if (N < 64 && (mask >> N)) {
            fprintf(stderr, "repfile: mask has bits at or above n\n");
            fclose(f); return 1;
        }
        if (idx < start || idx >= end) { idx++; continue; }
        idx++;
        A1mask = mask;
        a1 = __builtin_popcountll(mask);
        if (a1 > M) continue;
        nX1 = 0;
        for (i = 0; i < N; i++) if (!((mask >> i) & 1)) X1[nX1++] = i;
        for (i = 0; i < N; i++) { u64 val = 1; for (j = 0; j < N; j++) if ((mask >> j) & 1) val = mulm(val, subm(pts[i], pts[j])); g1[i] = val; }
        int a2min = (RMIN - a1 + 1) / 2; if (a2min < 1) a2min = 1;
        if (a2min < a2lo_arg) a2min = a2lo_arg;
        for (a2 = a2min; a2 <= a1 && a2 <= a2hi_arg; a2++) {
            u = M - a1; v = M - a2; D = u + v + 2;
            a3min = RMIN - a1 - a2; if (a3min < D) a3min = D;
            if (D > 8) { skipped_d++; continue; }
            for (i = 0; i < N; i++) { rho_run[i] = g1[i]; inA2[i] = 0; }
            dfs(0, 0, 0);
        }
    }
    fclose(f);
    if (skipped_d) {
        fprintf(stderr, "incomplete: %lld (a1,a2) shapes skipped with D > 8\n", skipped_d);
        return 1;
    }
    printf("DONE leaves=%lld hits=%lld\n", nleaf, nhit);
    fprintf(stderr, "DONE leaves=%lld hits=%lld\n", nleaf, nhit);
    return 0;
}
