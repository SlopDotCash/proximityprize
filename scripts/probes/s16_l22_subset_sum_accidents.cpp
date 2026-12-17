// Lane 22 (necessity audit), swarm 2026-12-16.
//
// Subset-sum fibres of mu_N inside F_p against characteristic zero.
//
// For N = 2^a and every prime p = 1 mod N up to pmax, enumerate all 2^N subsets T of mu_N in F_p
// and compute, for every size t, the largest fibre  max_s #{T : |T| = t, sum T = s}.  Compare with
// the characteristic-zero value  F0(N, t) = max over s1 = t mod 2 of C(N/2 - s1, (t - s1)/2)
// (2-power roots of unity: the only vanishing sums are unions of antipodal pairs).
// A prime is an "accident" for t when the F_p maximum exceeds F0(N, t).
//
// Norm bound (analysis, see report): a difference of two subset sums is sum c_i z^i, i < N/2,
// c_i in {-2..2}, so its norm is at most (sum c_i^2)^(N/4) <= (2N)^(N/4); a nonzero element in the
// prime above p has norm >= p.  Hence no accident for p > (2N)^(N/4)  (N = 16: 2^20 = 1048576).
//
// Usage: subset_sum_accidents N pmax          Output: one line per accident prime, then a summary.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

static u64 pw(u64 a, u64 e, u64 p) { u64 r = 1; a %= p; while (e) { if (e & 1) r = (unsigned __int128)r * a % p; a = (unsigned __int128)a * a % p; e >>= 1; } return r; }

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: N pmax\n"); return 1; }
    int N = atoi(argv[1]); u64 pmax = strtoull(argv[2], 0, 10);
    int h = N / 2;
    vector<u64> F0(N + 1, 0);
    for (int t = 0; t <= N; t++) {
        u64 best = 0;
        for (int s1 = t % 2; s1 <= min(t, h); s1 += 2) {
            int b = (t - s1) / 2; if (b > h - s1) continue;
            // C(h - s1, b)
            long double c = 1; for (int i = 0; i < b; i++) c = c * (h - s1 - i) / (i + 1);
            u64 cc = (u64)llroundl(c); if (cc > best) best = cc;
        }
        F0[t] = best;
    }
    printf("# N=%d  characteristic-zero maximal subset-sum fibres F0(t), t=0..N:", N);
    for (int t = 0; t <= N; t++) printf(" %llu", F0[t]);
    printf("\n");
    vector<char> comp(pmax + 1, 0);
    for (u64 i = 2; i * i <= pmax; i++) if (!comp[i]) for (u64 j = i * i; j <= pmax; j += i) comp[j] = 1;
    u64 nprimes = 0, naccident = 0, lastAccident = 0;
    vector<u64> lastPerT(N + 1, 0);
    u64 full = 1ULL << N;
    vector<unsigned> sums(full);
    vector<u64> keys(full);
    for (u64 p = N + 1; p <= pmax; p += N) {
        if (comp[p]) continue;
        nprimes++;
        // element of exact order N
        u64 g = 0;
        for (u64 x = 2; x < p; x++) { u64 y = pw(x, (p - 1) / N, p); if (pw(y, N / 2, p) == p - 1) { g = y; break; } }
        vector<u64> r(N); r[0] = 1; for (int i = 1; i < N; i++) r[i] = r[i - 1] * g % p;
        sums[0] = 0;
        for (u64 m = 1; m < full; m++) { int lb = __builtin_ctzll(m); u64 s = sums[m & (m - 1)] + r[lb]; if (s >= p) s -= p; sums[m] = (unsigned)s; }
        for (u64 m = 0; m < full; m++) keys[m] = ((u64)__builtin_popcountll(m) << 40) | sums[m];
        sort(keys.begin(), keys.end());
        vector<u64> mx(N + 1, 0);
        size_t i = 0;
        while (i < keys.size()) { size_t j = i; while (j < keys.size() && keys[j] == keys[i]) j++; int t = (int)(keys[i] >> 40); mx[t] = max<u64>(mx[t], j - i); i = j; }
        bool acc = false;
        for (int t = 0; t <= N; t++) if (mx[t] != F0[t]) { acc = true; lastPerT[t] = p; }
        if (acc) {
            naccident++; lastAccident = p;
            printf("%llu", p);
            for (int t = 0; t <= N; t++) printf(" %llu", mx[t]);
            printf("\n");
        }
    }
    printf("# primes p = 1 mod %d up to %llu: %llu;  accident primes: %llu;  largest: %llu\n", N, pmax, nprimes, naccident, lastAccident);
    printf("# largest accident prime per t:");
    for (int t = 0; t <= N; t++) printf(" %llu", lastPerT[t]);
    printf("\n");
    long double bound = powl(2.0L * N, N / 4.0L);
    printf("# norm bound (2N)^(N/4) = %.0Lf : %s\n", bound, (long double)lastAccident < bound ? "every accident prime lies below it" : "VIOLATED");
    return 0;
}
