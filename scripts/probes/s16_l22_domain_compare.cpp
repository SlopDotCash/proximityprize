// Lane 22 (necessity audit), swarm 2026-12-16.  DOMAIN COMPARISON variant of s16_l22_small_cases.cpp.
//
// Environment variable DOMAIN selects the evaluation set D (n distinct NONZERO points of F_p):
//   mu       mu_n (default; identical to s16_l22_small_cases.cpp)
//   ap       the arithmetic progression {1, 2, ..., n}
//   randS    n distinct nonzero points drawn with seed S
//   moebC    the Moebius image {1/(x - C) : x in mu_n} (C not in mu_n): must reproduce mu_n's list data
// For D != mu_n the orbit reduction is switched off (every support is its own representative),
// the columns are h_x = (x, x^2, ..., x^N), which span the same lines as the GRS parity-check columns
// of RS[D, k], and the arithmetic columns are the raw energies E_r(D) and max_{b != 0} |eta_b(D)| over
// ALL b (p <= etaMax).  Only L (column 2) is comparable across domains: W is not orbit-normalised for D != mu_n.
//
// Original header follows.
//
// Exact small cases: for a prime p = 1 mod n (n a power of two) and the Reed-Solomon code
// RS[F_p, mu_n, k], compute
//   coding side   L(e)  = largest number of codewords in a Hamming ball of radius e
//                 W(e)  = number of unordered (b+1)-tuples of e-subsets of mu_n that are the
//                         exact error supports of b+1 codewords around one common centre
//                         (b = (N-2)/r, N = n-k, r = N-e; only printed when r >= 2)
//   arithmetic    E_r   = #{(x,y) in mu_n^r x mu_n^r : sum x = sum y}  for r = 2..rmax,
//                 max over b != 0 of |eta_b|, eta_b = sum_{x in mu_n} e(bx/p)   (p <= etaMax)
//
// Method for L(e) (exact).  Syndrome of a word u: sigma_j = sum_x u(x) x^j, j = 1..N.
// Codewords within distance e of u <-> vectors v of weight <= e with the syndrome of u;
// distinct such vectors have distinct supports and |supp v u supp v'| >= N+1.
// sigma lies in the span <E> of {h_x : x in E}, |E| = e, iff the r = N-e Hankel equations
// sum_i z_i sigma_{i+j} = 0 (j = 1..r) hold, z = coefficients of the locator of E.
// Enumerate base tuples of b supports (pairwise overlap <= 2e-N-1, first one a representative
// of its orbit under x -> wx and x -> 1/x, both of which are isometries of the code up to
// column multipliers); when the common solution space is a line, every further support cuts
// it in at most one point; count multiplicities on the line and evaluate candidate points
// exactly (distinct exact supports).  Requires (N-2) divisible by r.
//
// Usage: small_cases n k e rmax etaMax p1 p2 ...     (primes < 2^30, = 1 mod n)
//        an argument "qx" (prime q < 2^15 followed by x) means the field F_{q^2}, n | q^2 - 1;
//        the additive character there is e(Tr(y)/q).
// Output: one line per prime.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;

static u64 P;                    // prime field: the field is F_P.  Extension: F_{P^2} = F_P[w]/(w^2 - DELTA)
static bool EXT = false;         // elements of F_{P^2} are packed as a + P*b  (a + b*w)
static u64 DELTA = 0, FS = 0;    // FS = number of field elements
static int n, K, e, N, R, B;
static u64 BM;                                         // floor(2^64 / P)
static inline u64 red(u64 s) {                           // s mod P for any s < 2^64
    u64 q = (u64)(((unsigned __int128)s * BM) >> 64);
    u64 r = s - q * P;
    while (r >= P) r -= P;
    return r;
}
static inline u64 mmp(u64 a, u64 b) { return red(a * b); }
static u64 invp(u64 a) {
    i64 t = 0, nt = 1, r = (i64)P, nr = (i64)(a % P);
    while (nr) { i64 q = r / nr; i64 x = t - q * nt; t = nt; nt = x; x = r - q * nr; r = nr; nr = x; }
    if (t < 0) t += P;
    return (u64)t;
}
static inline u64 fadd(u64 a, u64 b) {
    if (!EXT) { u64 s = a + b; return s >= P ? s - P : s; }
    u64 a0 = a % P, a1 = a / P, b0 = b % P, b1 = b / P; u64 c0 = a0 + b0, c1 = a1 + b1;
    if (c0 >= P) c0 -= P; if (c1 >= P) c1 -= P; return c0 + P * c1;
}
static inline u64 fneg(u64 a) {
    if (!EXT) return a ? P - a : 0;
    u64 a0 = a % P, a1 = a / P; return (a0 ? P - a0 : 0) + P * (a1 ? P - a1 : 0);
}
static inline u64 fsub(u64 a, u64 b) { return fadd(a, fneg(b)); }
static inline u64 mm(u64 a, u64 b) {
    if (!EXT) return red(a * b);
    u64 a0 = a % P, a1 = a / P, b0 = b % P, b1 = b / P;
    u64 c0 = red(a0 * b0 + mmp(DELTA, mmp(a1, b1))), c1 = red(a0 * b1 + a1 * b0);
    return c0 + P * c1;
}
static u64 inv(u64 a) {
    if (!EXT) return invp(a);
    u64 a0 = a % P, a1 = a / P;
    u64 nrm = (mmp(a0, a0) + P - mmp(DELTA, mmp(a1, a1))) % P; u64 iv = invp(nrm);
    return mmp(a0, iv) + P * mmp((P - a1) % P, iv);
}
static u64 pw(u64 a, u64 x) { u64 r = 1; while (x) { if (x & 1) r = mm(r, a); a = mm(a, a); x >>= 1; } return r; }

static vector<u64> root;                 // root[i] = g^i
static vector<u32> supMask;              // all e-subsets as masks, increasing
static vector<u64> supZflat; static int ZS;   // locator coefficients z_0..z_e, stride ZS
struct ZAcc { const u64* data() const { return p; } const u64* p; u64 operator[](int i) const { return p[i]; } };
struct ZTab { ZAcc operator[](size_t t) const { return ZAcc{ supZflat.data() + t * ZS }; } } supZ;
static vector<int> repIdx; static vector<int> repOrbit;
static string DOMAIN_ = "mu";

static void locator(u32 mask, vector<u64>& z) {
    z.assign(1, 1);
    for (int i = 0; i < n; i++) if (mask >> i & 1) {
        vector<u64> w(z.size() + 1, 0);
        u64 nx = fneg(root[i]);
        for (size_t j = 0; j < z.size(); j++) { w[j + 1] = fadd(w[j + 1], z[j]); w[j] = fadd(w[j], mm(z[j], nx)); }
        z.swap(w);
    }
}
static inline u32 rotl(u32 m, int s) { u32 full = (n == 32) ? 0xffffffffu : ((1u << n) - 1); s %= n; if (!s) return m; return ((m << s) | (m >> (n - s))) & full; }
static inline u32 negm(u32 m) { u32 r = 0; for (int i = 0; i < n; i++) if (m >> i & 1) r |= 1u << ((n - i) % n); return r; }

// Hankel dot: (A_E u)_j = sum_i z_i u_{i+j}, j = 0..R-1, u indexed 0..N-1
static inline u64 hdot(const u64* z, const u64* u, int j) {
    if (EXT) { u64 s = 0; for (int i = 0; i <= e; i++) s = fadd(s, mm(z[i], u[i + j])); return s; }
    u64 s = 0;                                           // p < 2^30: each product < 2^60
    int i = 0;
    for (; i + 8 <= e + 1; i += 8) {
        s += z[i] * u[i + j] + z[i + 1] * u[i + 1 + j] + z[i + 2] * u[i + 2 + j] + z[i + 3] * u[i + 3 + j];
        s += z[i + 4] * u[i + 4 + j] + z[i + 5] * u[i + 5 + j] + z[i + 6] * u[i + 6 + j] + z[i + 7] * u[i + 7 + j];
        s = red(s);
    }
    for (; i <= e; i++) s += z[i] * u[i + j];            // at most 7 more products: < 2^63
    return red(s);
}
static inline bool inSpan(const u64* z, const u64* sig) { for (int j = 0; j < R; j++) if (hdot(z, sig, j)) return false; return true; }

// exact list size at syndrome sig: number of distinct exact supports among all e-subsets E
// with sig in <E>.
static int exactList(const u64* sig) {
    vector<u32> masks;
    vector<u64> q(e);
    for (size_t t = 0; t < supMask.size(); t++) {
        const u64* z = supZ[t].data();
        if (!inSpan(z, sig)) continue;
        u32 m = supMask[t], ex = 0;
        for (int i = 0; i < n; i++) if (m >> i & 1) {
            // q = Z_E / (X - x_i) by synthetic division (q has degree e-1)
            u64 x = root[i]; u64 c = z[e];
            for (int d = e - 1; d >= 0; d--) { q[d] = c; c = fadd(z[d], mm(c, x)); }
            u64 s = 0; for (int d = 0; d < e; d++) s = fadd(s, mm(q[d], sig[d]));
            if (s) ex |= 1u << i;
        }
        masks.push_back(ex);
    }
    sort(masks.begin(), masks.end()); masks.erase(unique(masks.begin(), masks.end()), masks.end());
    return (int)masks.size();
}
static bool fullSupport(int t, const u64* sig) {
    const u64* z = supZ[t].data(); u32 m = supMask[t];
    u64 q[40];
    for (int i = 0; i < n; i++) if (m >> i & 1) {
        u64 x = root[i]; u64 c = z[e];
        for (int d = e - 1; d >= 0; d--) { q[d] = c; c = fadd(z[d], mm(c, x)); }
        u64 s = 0; for (int d = 0; d < e; d++) s = fadd(s, mm(q[d], sig[d]));
        if (!s) return false;
    }
    return true;
}

// nullspace of the stacked Hankel conditions of the supports in idx; returns dimension, basis in nb
static int nullspace(const vector<int>& idx, vector<vector<u64>>& nb) {
    int rows = (int)idx.size() * R;
    vector<vector<u64>> M(rows, vector<u64>(N, 0));
    for (size_t a = 0; a < idx.size(); a++) for (int j = 0; j < R; j++) for (int i = 0; i <= e; i++) M[a * R + j][i + j] = supZ[idx[a]][i];
    vector<int> pivcol; int rk = 0;
    for (int c = 0; c < N && rk < rows; c++) {
        int pr = -1; for (int r2 = rk; r2 < rows; r2++) if (M[r2][c]) { pr = r2; break; }
        if (pr < 0) continue;
        swap(M[pr], M[rk]); u64 iv = inv(M[rk][c]);
        for (int c2 = 0; c2 < N; c2++) M[rk][c2] = mm(M[rk][c2], iv);
        for (int r2 = 0; r2 < rows; r2++) if (r2 != rk && M[r2][c]) { u64 f = M[r2][c]; for (int c2 = 0; c2 < N; c2++) M[r2][c2] = fsub(M[r2][c2], mm(f, M[rk][c2])); }
        pivcol.push_back(c); rk++;
    }
    nb.clear();
    vector<char> isp(N, 0); for (int c : pivcol) isp[c] = 1;
    for (int f = 0; f < N; f++) if (!isp[f]) {
        vector<u64> v(N, 0); v[f] = 1;
        for (int r2 = 0; r2 < rk; r2++) v[pivcol[r2]] = fneg(M[r2][f]);
        nb.push_back(v);
    }
    return N - rk;
}

struct Res { int best; u64 W; u64 degenerate; u64 lines; };

static Res listProfile() {
    Res res; res.best = 1; res.W = 0; res.degenerate = 0; res.lines = 0;
    int S = (int)supMask.size(); int ovmax = 2 * e - N - 1;
    int best = (S > 0) ? 1 : 0; u64 W = 0, degen = 0, lines = 0;
    #pragma omp parallel
    {
        vector<vector<u64>> nb; vector<u64> keys; vector<u64> sig(N);
        vector<int> idx;
        u64 Wl = 0, dl = 0, ll = 0; int curRep = 0;
        auto bump = [&](int L) {
            if (L > best) {
                #pragma omp critical
                { if (L > best) best = L; }
            }
        };
        function<void(int)> rec = [&](int start) {
            int pos = (int)idx.size();
            if (pos < B) {
                for (int t = start; t < S; t++) {
                    if (t == idx[0]) continue;
                    bool ok = true;
                    for (int a = 0; a < pos && ok; a++) if (__builtin_popcount(supMask[t] & supMask[idx[a]]) > ovmax) ok = false;
                    if (!ok) continue;
                    idx.push_back(t); rec(t + 1); idx.pop_back();
                }
                return;
            }
            int d = nullspace(idx, nb);
            if (d == 0) return;
            if (d == 1) { bump(exactList(nb[0].data())); return; }
            if (d > 2) {
                dl++;
                vector<u64> s0 = nb[0]; for (int c = 0; c < N; c++) s0[c] = fadd(s0[c], nb[1][c]);
                bump(exactList(s0.data()));
                for (int t = start; t < S; t++) {
                    if (t == idx[0]) continue;
                    bool ok = true;
                    for (int a = 0; a < pos && ok; a++) if (__builtin_popcount(supMask[t] & supMask[idx[a]]) > ovmax) ok = false;
                    if (!ok) continue;
                    idx.push_back(t); rec(t + 1); idx.pop_back();
                }
                return;
            }
            ll++;
            vector<u64> v1 = nb[0], v2 = nb[1];
            const u64* u1 = v1.data(); const u64* u2 = v2.data();
            keys.clear();
            u32 cm = supMask[idx[0]]; for (int a = 1; a < pos; a++) cm &= supMask[idx[a]];
            int zc = 0;                                   // supports whose span contains the whole line
            for (int t = start; t < S; t++) {
                if (t == idx[0]) continue;
                {   // a further full-weight member overlaps every base support in <= ovmax sites
                    bool okv = true; u32 mt = supMask[t];
                    for (int a = 0; a < pos && okv; a++) if (__builtin_popcount(mt & supMask[idx[a]]) > ovmax) okv = false;
                    if (!okv) continue;
                }
                const u64* z = supZ[t].data();
                u64 pa = hdot(z, u1, 0), pb = hdot(z, u2, 0); bool ok = true;
                for (int j = 1; j < R && ok; j++) {
                    u64 aj = hdot(z, u1, j), bj = hdot(z, u2, j);
                    if (pa == 0 && pb == 0) { pa = aj; pb = bj; continue; }
                    if (mm(pa, bj) != mm(pb, aj)) ok = false;
                }
                if (!ok) continue;
                if (pa == 0 && pb == 0) { dl++; zc++; continue; }
                if (supMask[t] & cm) continue;            // meets the line only in a weight-one syndrome
                u64 key;
                if (pa == 0) key = FS;                     // (s,t) = (1,0)
                else key = mm(pb, inv(fneg(pa)));          // s/t with s*pa + t*pb = 0
                if (R >= 2 && pos == B) {
                    u64 s = (key == FS) ? 1 : key, tt = (key == FS) ? 0 : 1;
                    for (int c = 0; c < N; c++) sig[c] = fadd(mm(s, u1[c]), mm(tt, u2[c]));
                    bool fs = fullSupport(t, sig.data());
                    for (int a = 0; a < pos && fs; a++) fs = fullSupport(idx[a], sig.data());
                    if (fs) Wl += repOrbit[curRep];
                }
                keys.push_back(key);
            }
            // generic points of the line: needed when rank-0 thirds exist, and to certify the base
            // tuple itself as a list (cells in which no further member exists, so L = b)
            if ((zc > 0 && pos + zc + 1 > best) || best < pos) {
                for (u64 mlt = 1; mlt <= 3; mlt++) {
                    for (int c = 0; c < N; c++) sig[c] = fadd(u1[c], mm(mlt, u2[c]));
                    bump(exactList(sig.data()));
                }
            }
            if (keys.empty()) return;
            sort(keys.begin(), keys.end());
            size_t i = 0;
            while (i < keys.size()) {
                size_t j = i; while (j < keys.size() && keys[j] == keys[i]) j++;
                int cand = pos + zc + (int)(j - i);
                if (cand + 1 > best) {   // +1: one member of weight < e may be missed by the scan
                    u64 s = (keys[i] == FS) ? 1 : keys[i], tt = (keys[i] == FS) ? 0 : 1;
                    for (int c = 0; c < N; c++) sig[c] = fadd(mm(s, u1[c]), mm(tt, u2[c]));
                    bump(exactList(sig.data()));
                }
                i = j;
            }
        };
        #pragma omp for schedule(dynamic, 1)
        for (int rp = 0; rp < (int)repIdx.size(); rp++) {
            curRep = rp; idx.clear(); idx.push_back(repIdx[rp]);
            rec(0);
        }
        #pragma omp critical
        { W += Wl; degen += dl; lines += ll; }
    }
    res.best = best; res.W = W; res.degenerate = degen; res.lines = lines;
    return res;
}

// additive energies E_2..E_rmax of mu_n in F_p
static void energies(int rmax, vector<u64>& E) {
    E.assign(rmax + 1, 0);
    vector<u64> cur(root.begin(), root.begin() + n), nxt;
    for (int r = 1; r <= rmax; r++) {
        if (r > 1) {
            nxt.clear(); nxt.reserve(cur.size() * n);
            for (u64 a : cur) for (int i = 0; i < n; i++) nxt.push_back(fadd(a, root[i]));
            cur.swap(nxt);
        }
        vector<u64> srt(cur); sort(srt.begin(), srt.end());
        u64 en = 0; size_t i = 0;
        while (i < srt.size()) { size_t j = i; while (j < srt.size() && srt[j] == srt[i]) j++; en += (u64)(j - i) * (u64)(j - i); i = j; }
        E[r] = en;
    }
}
// characteristic-zero energies via exponent vectors in Z^{n/2}
static void energies0(int rmax, vector<u64>& E) {
    E.assign(rmax + 1, 0);
    int h = n / 2;
    typedef vector<signed char> V;
    map<V, u64> cur; V zero(h, 0); cur[zero] = 1;
    for (int r = 1; r <= rmax; r++) {
        map<V, u64> nx;
        for (auto& kv : cur) for (int i = 0; i < n; i++) { V v = kv.first; if (i < h) v[i]++; else v[i - h]--; nx[v] += kv.second; }
        cur.swap(nx);
        u64 en = 0; for (auto& kv : cur) en += kv.second * kv.second;
        E[r] = en;
    }
}
static double maxEta() {
    const double tp = 2 * M_PI / (double)P;
    if (DOMAIN_ != "mu" && !EXT) {
        double best = 0;
        for (u64 b = 1; b < P; b++) {
            double s = 0; for (int i = 0; i < n; i++) s += cos(tp * (double)mm(b, root[i]));
            double si = 0; for (int i = 0; i < n; i++) si += sin(tp * (double)mm(b, root[i]));
            double a = sqrt(s * s + si * si); if (a > best) best = a;
        }
        return best;
    }
    if (EXT) {   // additive character e(Tr(y)/P), Tr(a + b*w) = 2a; all nonzero frequencies
        double best = 0;
        for (u64 b = 1; b < FS; b++) {
            double s = 0; for (int i = 0; i < n; i++) s += cos(tp * (double)(2 * (mm(b, root[i]) % P) % P));
            s = fabs(s); if (s > best) best = s;
        }
        return best;
    }
    // one representative per coset of mu_n in F_p^*: b = h^j, j < (p-1)/n, h a primitive root
    u64 ph = P - 1; vector<u64> fac; u64 m = ph;
    for (u64 d = 2; d * d <= m; d++) if (m % d == 0) { fac.push_back(d); while (m % d == 0) m /= d; }
    if (m > 1) fac.push_back(m);
    u64 h = 2;
    for (;; h++) { bool ok = true; for (u64 f : fac) if (pw(h, ph / f) == 1) { ok = false; break; } if (ok) break; }
    u64 cos_n = ph / n; double best = 0; u64 b = 1;
    for (u64 j = 0; j < cos_n; j++) {
        double s = 0; for (int i = 0; i < n / 2; i++) s += cos(tp * (double)mm(b, root[i]));
        s = fabs(2 * s); if (s > best) best = s;
        b = mm(b, h);
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 7) { fprintf(stderr, "usage: n k e rmax etaMax primes...\n"); return 1; }
    n = atoi(argv[1]); K = atoi(argv[2]); e = atoi(argv[3]); int rmax = atoi(argv[4]); u64 etaMax = strtoull(argv[5], 0, 10);
    N = n - K; R = N - e;
    if (getenv("DOMAIN")) DOMAIN_ = getenv("DOMAIN");
    printf("# DOMAIN=%s\n", DOMAIN_.c_str());
    bool doList = (e > 0);
    if (doList) { if (R < 1 || (N - 2) % R) { fprintf(stderr, "need r | N-2\n"); return 1; } B = (N - 2) / R; }
    vector<u64> E0; energies0(rmax, E0);
    printf("# n=%d k=%d e=%d N=%d r=%d b=%d char0 energies:", n, K, e, N, R, B);
    for (int r = 2; r <= rmax; r++) printf(" E%d=%llu", r, E0[r]);
    printf("\n# columns: p L W(triples) degenerate lines  E_r-E_r^0 (r=2..rmax)  maxEta/sqrt(n)\n");
    for (int a = 6; a < argc; a++) {
        string arg = argv[a]; EXT = (!arg.empty() && arg.back() == 'x'); if (EXT) arg.pop_back();
        P = strtoull(arg.c_str(), 0, 10);
        BM = (u64)((((unsigned __int128)1) << 64) / P);
        FS = EXT ? P * P : P;
        if ((FS - 1) % n) { fprintf(stderr, "skip %s\n", argv[a]); continue; }
        if (EXT) { DELTA = 2; { bool was = EXT; EXT = false; while (pw(DELTA, (P - 1) / 2) == 1) DELTA++; EXT = was; } }
        // element of order n
        u64 g = 0; u64 minus1 = fneg(1);
        for (u64 x = 2; x < FS; x++) { u64 y = pw(x, (FS - 1) / n); if (pw(y, n / 2) == minus1) { g = y; break; } }
        root.assign(n, 1); for (int i = 1; i < n; i++) root[i] = mm(root[i - 1], g);
        if (DOMAIN_ != "mu") {
            if (EXT) { fprintf(stderr, "DOMAIN only for prime fields\n"); return 1; }
            vector<u64> D;
            if (DOMAIN_ == "ap") { for (int i = 1; i <= n; i++) D.push_back((u64)i % P); }
            else if (DOMAIN_.rfind("rand", 0) == 0) {
                mt19937_64 rng(strtoull(DOMAIN_.c_str() + 4, 0, 10) * 1000003ULL + P);
                set<u64> S; while ((int)S.size() < n) { u64 x = rng() % P; if (x) S.insert(x); }
                D.assign(S.begin(), S.end());
            } else if (DOMAIN_.rfind("moeb", 0) == 0) {
                u64 c = strtoull(DOMAIN_.c_str() + 4, 0, 10) % P;
                for (int i = 0; i < n; i++) { if (root[i] == c) { fprintf(stderr, "c in mu_n\n"); return 1; } D.push_back(inv(fsub(root[i], c))); }
            } else { fprintf(stderr, "unknown DOMAIN\n"); return 1; }
            set<u64> chk(D.begin(), D.end());
            if ((int)chk.size() != n || chk.count(0)) { fprintf(stderr, "domain not n distinct nonzero points\n"); return 1; }
            root = D;
        }
        Res res; res.best = 0; res.W = 0; res.degenerate = 0; res.lines = 0;
        if (doList) {
            supMask.clear(); repIdx.clear(); repOrbit.clear();
            u32 lim = (n == 32) ? 0xffffffffu : (1u << n);
            for (u32 m = 0; m < lim; m++) if (__builtin_popcount(m) == e) supMask.push_back(m);
            ZS = e + 1 + R + 2; supZflat.assign(supMask.size() * ZS, 0);
            for (size_t t = 0; t < supMask.size(); t++) { vector<u64> z; locator(supMask[t], z); for (int i = 0; i <= e; i++) supZflat[t * ZS + i] = z[i]; }
            for (size_t t = 0; t < supMask.size(); t++) {
                u32 m = supMask[t]; u32 mn = m; set<u32> orb;
                u32 nm = negm(m);
                for (int s = 0; s < n; s++) { u32 a = rotl(m, s), b2 = rotl(nm, s); orb.insert(a); orb.insert(b2); if (a < mn) mn = a; if (b2 < mn) mn = b2; }
                if (DOMAIN_ != "mu") { repIdx.push_back((int)t); repOrbit.push_back(1); continue; }
                if (mn == m) { repIdx.push_back((int)t); repOrbit.push_back((int)orb.size()); }
            }
            res = listProfile();
        }
        vector<u64> E; energies(rmax, E);
        printf("%s %d %llu %llu %llu ", argv[a], res.best, res.W, res.degenerate, res.lines);
        if (DOMAIN_ != "mu") { for (int r = 2; r <= rmax; r++) printf(" E%d=%llu", r, E[r]); }
        else for (int r = 2; r <= rmax; r++) printf(" %lld", (i64)E[r] - (i64)E0[r]);
        if (FS <= etaMax) printf("  %.5f", maxEta() / sqrt((double)n)); else printf("  nan");
        printf("\n"); fflush(stdout);
    }
    return 0;
}
