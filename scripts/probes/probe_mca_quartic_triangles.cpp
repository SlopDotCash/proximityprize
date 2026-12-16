// Two overlapping triangles on the 32nd roots of unity.
// Compile with c++ -O3 -std=c++17 probe_mca_quartic_triangles.cpp -o /tmp/triangles
// See docs/research/proximity-gap/mca-quartic-triangles.md for the proof.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error "The verification requires assertions."
#endif

namespace {
using Mask = std::uint32_t;
using Wide = std::uint64_t;
using Bits = __uint128_t;
using Coeff = std::array<int, 16>;
constexpr Mask bit(int i) { return Mask{1} << i; }

// Remove the least element of a nonempty set.
int take(Mask &s) {
    int i = __builtin_ctz(s);
    s &= s - 1;
    return i;
}

Mask move_set(Mask s, int a, int b) {
    Mask out = 0;
    while (s) out |= bit((a * take(s) + b + 1024) % 32);
    return out;
}

bool representative(Mask s) {
    for (int a = 1; a < 32; a += 2)
        for (int b = 0; b < 32; ++b)
            if (move_set(s, a, b) < s) return false;
    return true;
}

// Exact high and low limbs of p^d. Stop at the first high limb >= 8.
// The largest product before truncation has at most 131+42 bits.
bool admissible(Wide p) {
    assert(3 <= p && p < (Wide{1} << 42));
    Bits low = 1;
    Wide high = 0;
    do {
        Bits x = Bits(Wide(low)) * p;
        Bits y = (low >> 64) * p + (x >> 64);
        high = high * p + Wide(y >> 64);
        low = (y << 64) | Wide(x);
    } while (high < 8);
    return high == 8 && (low & 31) == 1;
}

constexpr int limit = 1 << 22;
bool composite[limit];
bool good[limit];
std::vector<int> primes;
std::unordered_map<Wide, bool> large;

void prepare() {
    good[0] = true;
    for (int p = 3; p < limit; p += 2) {
        if (composite[p]) continue;
        primes.push_back(p);
        bool keep = admissible(p);
        for (int j = p; j < limit; j += 2 * p) {
            if (j > p) composite[j] = true;
            if (keep) good[j] = true;
        }
    }
}

// True for zero and for odd integers divisible by an admissible prime.
bool possible(Wide n) {
    if (n < limit) return good[n];
    auto [it, fresh] = large.emplace(n, false);
    if (!fresh) return it->second;
    for (Wide p : primes) {
        if (p * p > n) break;
        if (n % p != 0) continue;
        if (good[p]) return it->second = true;
        do { n /= p; } while (n % p == 0);
        if (n < limit) return it->second = good[n];
    }
    return it->second = admissible(n);
}

// Multiply f(z) by f(-z) in Z[z]/(z^N+1), with output variable z^2.
template<std::size_t N, class T>
std::array<T, N / 2> descend(const std::array<T, N> &f) {
    std::array<T, N / 2> out{};
    for (int i = 0; i < int(N); ++i) {
        for (int j = i; j < int(N); j += 2) {
            int k = (i + j) / 2;
            T term = (i == j ? 1 : 2) * f[i] * f[j];
            if ((k >= int(N / 2)) != (i % 2 != 0)) term = -term;
            out[k % (N / 2)] += term;
        }
    }
    return out;
}

Wide maximum = 0;
Wide comparisons = 0;

// Odd prime divisors of the absolute norm of a*b-c*d. All four
// inputs have coefficient 1-norm <=16, so the respective norm bounds
// are 2^9, 2^18, 2^36 and 2^72. The last step uses signed 128-bit words.
bool edge(const Coeff &a, const Coeff &b, const Coeff &c, const Coeff &d) {
    ++comparisons;
    std::array<std::int64_t, 16> f{};
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            f[(i + j) % 16] += (i + j < 16 ? 1 : -1) * (a[i] * b[j] - c[i] * d[j]);
    auto w = descend(descend(f));
    std::array<__int128_t, 4> v{w[0], w[1], w[2], w[3]};
    auto [u, t] = descend(v);
    // The final norm is u^2+t^2. Check the reduction on every input.
    assert(!u || !t || u == t || u == -t);
    if (!u) u = t;
    if (!u) return true;
    if (u < 0) u = -u;
    while (!(u & 1)) u >>= 1;
    assert(u < (__int128_t{1} << 42));
    maximum = std::max(maximum, Wide(u));
    return possible(Wide(u));
}

struct Quartic {
    Mask sites;
    Coeff at[32]{};

    explicit Quartic(Mask s) : sites(s) {
        for (Mask grid = ~s; grid;) {
            int i = take(grid);
            auto &f = at[i];
            f[0] = 1;
            for (Mask roots = s; roots;) {
                int j = take(roots);
                Coeff next{};
                for (int k = 0; k < 16; ++k) {
                    next[(k+i)%16] += ((k+i)%32 < 16 ? 1 : -1) * f[k];
                    next[(k+j)%16] -= ((k+j)%32 < 16 ? 1 : -1) * f[k];
                }
                f = next;
            }
        }
    }
};

using Graph = std::array<Mask, 32>;
struct Witness { Mask p, q, r, t; };
std::vector<Witness> witnesses;

// Enumerate cliques in increasing order of their sites.
template<int size, class Visit>
void cliques(const Graph &g, Mask s, Mask used, const Visit &visit) {
    if constexpr (size == 0) {
        visit(used);
    } else {
        while (s) {
            int i = take(s);
            cliques<size-1>(g, s & g[i], used | bit(i), visit);
        }
    }
}

void examine(const Quartic &p, const Quartic &q) {
    Graph g{};
    Mask remaining = ~(p.sites | q.sites);
    int count = 0;
    for (Mask first = remaining; first;) {
        int i = take(first);
        for (Mask second = first; second;) {
            int j = take(second);
            if (edge(p.at[i], q.at[j], p.at[j], q.at[i])) {
                g[i] |= bit(j);
                g[j] |= bit(i);
                ++count;
            }
        }
    }
    if (count < 9) return;
    cliques<4>(g, remaining, 0, [&](Mask r) {
        cliques<3>(g, remaining ^ r, 0, [&](Mask t) {
            witnesses.push_back({p.sites, q.sites, r, t});
        });
    });
}

void compare() {
    Wide swaps = 0, disjoint = 0, survivors = 0;
    for (auto [p, q, r, t] : witnesses) {
        for (auto [u, v, w, s] : witnesses) {
            for (int a = 1; a < 32; a += 2) for (int b = 0; b < 32; ++b) {
                Mask x = move_set(u, a, b);
                if (__builtin_popcount(x & p) != 3 || (x & q)) continue;
                Mask y = move_set(v, a, b);
                if (__builtin_popcount(y & q) != 3 || (y & p)) continue;
                ++swaps;
                Mask z = move_set(w, a, b), h = move_set(s, a, b);
                if (((x | y) & (r | t)) || ((p | q) & (z | h))) continue;
                ++disjoint;
                if (__builtin_popcount(t & h) == 2) ++survivors;
            }
        }
    }
    std::printf("paired rows %llu, disjoint %llu, survivors %llu\n", swaps, disjoint, survivors);
    assert(!survivors);
}
} // namespace

int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) {
        std::fprintf(stderr, "usage: probe_mca_quartic_triangles (no arguments)\n");
        return 2;
    }
    prepare();
    std::vector<Quartic> all;
    for (int i=0; i<32; ++i) for (int j=0; j<i; ++j)
        for (int k=0; k<j; ++k) for (int l=0; l<k; ++l)
            all.emplace_back(bit(i)|bit(j)|bit(k)|bit(l));
    int reps = 0, pairs = 0;
    for (const Quartic &p : all) {
        if (!representative(p.sites)) continue;
        ++reps;
        for (const Quartic &q : all) if (!(p.sites & q.sites)) {
            ++pairs;
            examine(p, q);
        }
        if (reps % 10 == 0) {
            std::printf("%d representatives, %zu rows\n", reps, witnesses.size());
            std::fflush(stdout);
        }
    }
    std::printf("%zu quartics, %d representatives, %d pairs, %llu tests, max %llu, %zu rows\n",
                all.size(), reps, pairs, comparisons, maximum, witnesses.size());
    assert(all.size()==35960 && reps==100 && pairs==2047500 && comparisons==565110000);
    compare();
}
