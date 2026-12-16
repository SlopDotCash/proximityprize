/* reps.c -- orbit representatives of a-subsets of Z/n (n <= 32) under i -> t i + b, t odd.
   A subset (bitmask) is a representative iff it is numerically minimal in its orbit.
   usage: reps n a > file   (one hex mask per line) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32;
static int n;
static u32 full;
static u32 tab[32][4][256];
static inline u32 rot(u32 x, int b) { return b == 0 ? x : (((x << b) | (x >> (n - b))) & full); }
static int parse_int(const char *s, int *out) {
    for (const char *q = s; *q; q++) if (*q < '0' || *q > '9') return 0;
    char *end;
    long v = strtol(s, &end, 10);
    if (end == s || *end != '\0' || v < -1000 || v > 1000) return 0;
    *out = (int)v;
    return 1;
}
int main(int argc, char **argv) {
    int a;
    if (argc != 3 || !parse_int(argv[1], &n) || !parse_int(argv[2], &a) ||
        n < 1 || n > 32 || a < 0 || a > n) {
        fprintf(stderr, "usage: reps n a   (1 <= n <= 32, 0 <= a <= n)\n");
        return 1;
    }
    full = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    int t, byte, val, i;
    for (t = 1; t < n; t += 2)
        for (byte = 0; byte < 4; byte++)
            for (val = 0; val < 256; val++) {
                u32 r = 0;
                for (i = 0; i < 8; i++) if ((val >> i) & 1) { int bit = byte * 8 + i; if (bit < n) r |= 1u << ((t * bit) % n); }
                tab[t][byte][val] = r;
            }
    /* a == 32 must not shift a 32-bit value by 32 (undefined behaviour). */
    u32 low = (a == 0) ? 0 : (a == 32) ? 0xffffffffu : ((1u << a) - 1);
    u32 x = low;
    long cnt = 0;
    u32 last = low << (n - a);
    while (1) {
        int ok = 1, b;
        for (b = 1; b < n && ok; b++) if (rot(x, b) < x) ok = 0;
        for (t = 3; t < n && ok; t += 2) {
            u32 y = tab[t][0][x & 255] | tab[t][1][(x >> 8) & 255] | tab[t][2][(x >> 16) & 255] | tab[t][3][(x >> 24) & 255];
            for (b = 0; b < n; b++) if (rot(y, b) < x) { ok = 0; break; }
        }
        if (ok) { printf("%x\n", x); cnt++; }
        if (x == last) break;
        /* Gosper */
        u32 c = x & -x, r = x + c;
        x = (((r ^ x) >> 2) / c) | r;
    }
    fprintf(stderr, "n=%d a=%d reps=%ld\n", n, a, cnt);
    return 0;
}
