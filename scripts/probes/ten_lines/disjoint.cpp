// Six crossings between disjoint anchors among eleven four-hit lines.
// See docs/research/proximity-gap/disjoint-lines.md for the reduction.
// g++ -std=c++17 -O3 -Wall -Wextra disjoint.cpp -o /tmp/disjoint
#ifdef NDEBUG
#error "This census requires assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using u = uint64_t;
using wide = unsigned __int128;
constexpr u P = 0xffffffff00000001ULL;
constexpr int ALL = 65535;

inline u add(u x, u y) { return x >= P - y ? x - (P - y) : x + y; }
inline u sub(u x, u y) { return x >= y ? x - y : P - y + x; }
// 2^64 = 2^32 - 1 and 2^96 = -1 modulo the Goldilocks prime.
inline u mul(u x, u y) {
  wide t = wide(x) * y;
#ifdef DIRECT_REDUCTION
  return t % P;
#else
  u lo = t;
  u upper = t >> 64;
  return add(sub(lo >= P ? lo - P : lo, upper >> 32),
             (upper & 0xffffffffULL) * 0xffffffffULL);
#endif
}
u pw(u x, u e) {
  u r = 1;
  for (; e; x = mul(x, x), e >>= 1)
    if (e & 1)
      r = mul(r, x);
  return r;
}
u X[16], R[16][16][16];
array<int, 128> G[65536];
int low(int m) { return __builtin_ctz(m); }
int card(int m) { return __builtin_popcount(m); }
vector<int> elems(int m) {
  vector<int> r;
  for (; m; m &= m - 1)
    r.push_back(low(m));
  return r;
}
u grid[8][16];
int outside[8], gain[8], counts[8], sets[8][16], C[9];
u val[8][16];
int A, B, orbits;
constexpr int cutoff = 6;
long long nodes = 0;
long long allocated[10], trials[10], feasible[10];
int marked[16], la[16], lb[16], active;
u y[16];
#define EACH(i, s)                                                             \
  for (int mask_##i = (s), i = 0;                                              \
       mask_##i && (i = __builtin_ctz(mask_##i), true);                        \
       mask_##i &= mask_##i - 1)
int bucket[8][16], available[8];
struct Line {
  int s;
  u value[3];
};
bool compatible(const Line &a, const Line &b) {
  if (card(a.s & b.s) > 1)
    return false;
  for (int i = 0; i < 3; i++)
    if (a.value[i] != P && b.value[i] != P && a.value[i] != b.value[i])
      return false;
  return true;
}
u at(int a, int b, int c) {
  return add(y[a], mul(sub(y[b], y[a]), R[a][b][c]));
}
long long screens[9], triples[9];
// Each marked set has four sites. Ban its pairs before trying to
// complete the last three sets. A mark at a free site forces a value
// only when two known sites have already fixed the new line.
void examine(int rem, int used) {
  int f = card(rem);
  assert(f <= 3);
  ++allocated[f];
  int ok[16];
  for (int &o : ok)
    o = ALL;
  auto ban = [&](int s) { EACH(i, s) ok[i] &= ~s; };
  ban(A);
  ban(B);
  EACH(t, used) {
    int m = marked[t] | (1 << la[t]) | (1 << lb[t]);
    assert(card(m) == 4);
    ban(m);
  }
  int ext = ALL ^ A ^ B;
  // With all sites assigned, an extra crossing has to occur twice.
  // Every other extra support contains its own unused exterior triple.
  if (!f) {
    int seen = 0, both = 0;
    for (int i : available) {
      both |= seen & i;
      seen |= i;
    }
    int need = 3 - card(both & ~used);
    if (need > 0) {
      int start = ext;
      EACH(a, ext) {
        start ^= 1 << a;
        int rest = start & ok[a];
        EACH(b, start & ok[a]) {
          rest ^= 1 << b;
          EACH(c, rest & ok[b]) if (at(a, b, c) == y[c])-- need;
        }
      }
      if (need > 0)
        return;
    }
  }
  ++screens[f];
  int free = 0;
  EACH(i, rem) free |= 1 << outside[i];
  int known = ALL ^ free;
  vector<Line> lines;
  int later = known;
  EACH(a, known) {
    later ^= 1 << a;
    int next = later & ok[a];
    EACH(b, later & ok[a]) {
      next ^= 1 << b;
      int more = free & ok[a] & ok[b];
      EACH(i, next & ok[b]) if (at(a, b, i) == y[i]) more |= 1 << i;
      int tail = more;
      EACH(c, more) {
        tail ^= 1 << c;
        EACH(d, tail & ok[c]) {
          Line l{(1 << a) | (1 << b) | (1 << c) | (1 << d), {P, P, P}};
          int j = 0;
          EACH(i, free) {
            if (l.s >> i & 1)
              l.value[j] = at(a, b, i);
            ++j;
          }
          lines.push_back(l);
        }
      }
    }
  }
  // Overcount a possible one-known-site line by leaving its values
  // unconstrained, even if a second line already fixes a free value.
  if (f == 3) {
    EACH(a, known)
    if ((ok[a] & free) == free) lines.push_back({free | (1 << a), {P, P, P}});
  }
  if (lines.size() < 3)
    return;
  ++triples[f];
  for (int i = 0; i < (int)lines.size(); i++)
    for (int j = 0; j < i; j++)
      if (compatible(lines[i], lines[j]))
        for (int k = 0; k < j; k++)
          if (compatible(lines[i], lines[k]) &&
              compatible(lines[j], lines[k])) {
            if (feasible[f]++ < 4) {
              cout << "solution " << f << " " << hex << A << " " << B << " "
                   << used;
              EACH(e, used)
                  cout << " " << (marked[e] | (1 << la[e]) | (1 << lb[e]));
              cout << " / " << lines[i].s << " " << lines[j].s << " "
                   << lines[k].s << dec << endl;
            }
            return;
          }
}
// Place the remaining marks at distinct sites, including the two
// marks on any crossing with no shared exterior site.
void singles(int rem, int used, int todo, int fresh, int lower = 0) {
  if (!todo) {
    if (!fresh) {
      examine(rem, used);
      return;
    }
    int first = fresh & -fresh;
    singles(rem, used, first, fresh ^ first);
    return;
  }
  int e = low(todo);
  EACH(j, rem & (-1U << lower)) {
    int v = outside[j];
    y[v] = grid[j][e];
    available[j] = bucket[j][e];
    bool second = !marked[e];
    marked[e] ^= 1 << v;
    singles(rem ^ (1 << j), used, second ? todo : (todo ^ (1 << e)), fresh,
            second ? j + 1 : 0);
    marked[e] ^= 1 << v;
  }
}
// Complete the set of six crossing edges.
void choose(int rem, int used, int todo, int fresh, int pool, int need) {
  if (!need) {
    ++trials[card(rem) - card(todo) - 2 * card(fresh)];
    singles(rem, used | fresh, todo, fresh);
    return;
  }
  EACH(e, pool) {
    pool ^= 1 << e;
    choose(rem, used, todo, fresh | (1 << e), pool, need - 1);
  }
}
// Visit all exterior sites carrying two or more marks. The decisions
// at a site are an arbitrary subset of one equal-value class, or skip.
// C[pos] bounds the marks still possible at the unprocessed sites.
void process(int pos, int rem, int twice, int once) {
  int got = 2 * card(twice) + card(once);
  if (card(rem) + C[pos] < 12 - got)
    return;
  if (pos == 8) {
    ++nodes;
    choose(rem, twice | once, once, 0, active & ~(once | twice),
           6 - card(once | twice));
    return;
  }
  for (int j = 0; j < counts[pos]; j++) {
    int avail = sets[pos][j] & ~twice;
    for (int e = avail; e; e = (e - 1) & avail) {
      if (card(e) < 2 || card(twice | once | e) > 6)
        continue;
      int v = outside[pos];
      y[v] = val[pos][j];
      available[pos] = sets[pos][j];
      EACH(i, e) marked[i] ^= 1 << v;
      process(pos + 1, rem, twice | (once & e), once ^ e);
      EACH(i, e) marked[i] ^= 1 << v;
    }
  }
  process(pos + 1, rem | (1 << pos), twice, once);
}
// At a fixed pair of anchors compute all possible roots of the
// normalized second line from collisions, using P for infinity.
void block() {
  ++orbits;
  auto a = elems(A), b = elems(B), c = elems(ALL ^ A ^ B);
  for (int v = 0; v < 8; v++)
    outside[v] = c[v];
  vector<u> tau;
  for (int v : c)
    for (int i : a)
      for (int j : b)
        for (int k : a)
          if (i < k)
            for (int l : b)
              if (j != l) {
                u r = R[i][j][v], s = R[k][l][v];
                u q = r == s ? P
                             : mul(sub(mul(r, X[j]), mul(s, X[l])),
                                   pw(sub(r, s), P - 2));
                tau.push_back(q);
              }
  sort(tau.begin(), tau.end());
  for (auto it = tau.begin(); it != tau.end();) {
    auto end = upper_bound(it, tau.end(), *it);
    int m = end - it;
    u q = *it;
    it = end;
    if (m < 2 * cutoff - 8)
      continue;
    // If the intersection lies on an anchor, edges through that
    // site would be identical to an anchor. See the norm check.
    int forbidden = 0;
    for (int j = 0; j < 16; j++)
      if ((A | B) >> j & 1)
        if (q == X[j])
          forbidden = j + 1;
    int av = 0;
    for (int i : a)
      y[i] = 0;
    for (int j : b)
      y[j] = q == P ? 1 : sub(X[j], q);
    for (int i : a)
      for (int j : b) {
        if (i + 1 == forbidden || j + 1 == forbidden)
          continue;
        for (int v = 0; v < 8; v++)
          grid[v][av] = mul(R[i][j][c[v]], q == P ? 1 : sub(X[j], q));
        la[av] = i;
        lb[av] = j;
        av++;
      }
    // A singleton may use each site for free. The twelve marks
    // need at least four further positions from equal-value classes.
    int credit = 0;
    for (int v = 0; v < 8; v++) {
      int done = 0;
      gain[v] = 0;
      counts[v] = 0;
      for (int e = 0; e < av; e++)
        if (!(done >> e & 1)) {
          int w = 1 << e;
          for (int l = e + 1; l < av; l++)
            if (grid[v][l] == grid[v][e])
              w |= 1 << l;
          done |= w;
          EACH(i, w) bucket[v][i] = w;
          if (card(w) >= 2) {
            val[v][counts[v]] = grid[v][e];
            sets[v][counts[v]++] = w;
            gain[v] = max(gain[v], card(w) - 1);
          }
        }
      credit += gain[v];
    }
    if (credit < 2 * cutoff - 8)
      continue;
    for (int v = 7; v >= 0; v--)
      C[v] = C[v + 1] + 1 + gain[v];
    active = (1 << av) - 1;
    process(0, 0, 0, 0);
  }
}
int main(int argc, char** argv) {
  (void)argv;
  if (argc != 1) {
    std::cerr << "usage: disjoint (no arguments)\n";
    return 2;
  }
  u z = pw(7, (P - 1) / 16);
  assert(pw(z, 8) == P - 1);
  for (int i = 0; i < 16; i++)
    X[i] = pw(z, i);
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < 16; j++)
      if (i != j) {
        const u inv = pw(sub(X[j], X[i]), P - 2);
        assert(mul(inv, sub(X[j], X[i])) == 1);
        for (int v = 0; v < 16; v++)
          R[i][j][v] = mul(sub(X[v], X[i]), inv);
      }
  // Affine permutations of the exponents and exchange of the two
  // anchors. Canonicalize on the cyclotomic field before reduction.
  vector<int> rows, small;
  for (int a = 0; a <= ALL; a++)
    if (card(a) == 4) {
      rows.push_back(a);
      int g = 0;
      for (int u = 1; u < 16; u += 2)
        for (int b = 0; b < 16; b++) {
          int q = 0;
          for (int i : elems(a))
            q |= 1 << ((i * u + b) & 15);
          G[a][g++] = q;
        }
      if (*min_element(G[a].begin(), G[a].end()) == a)
        small.push_back(a);
    }
  for (int a : small)
    for (int b : rows)
      if (!(a & b)) {
        bool ok = true;
        for (int i = 0; i < 128; i++)
          if (min(G[a][i], G[b][i]) < a ||
              (min(G[a][i], G[b][i]) == a && max(G[a][i], G[b][i]) < b)) {
            ok = false;
            break;
          }
        if (ok)
          A = a, B = b, block();
      }
  cout << "orbits " << orbits << " nodes " << nodes << "\n";
  for (int i = 0; i < 9; i++)
    if (allocated[i])
      cout << i << " node " << trials[i] << " allocated " << allocated[i]
           << " checked " << screens[i] << " triples " << triples[i]
           << " feasible " << feasible[i] << "\n";
  assert(orbits == 3723 && nodes == 926375);
  const long long expected[] = {69052764, 1219458, 3892, 3};
  for (int i = 0; i < 4; i++) {
    assert(allocated[i] == expected[i]);
    assert(feasible[i] == 0);
  }
}
